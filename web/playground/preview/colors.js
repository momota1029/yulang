// Immediate paint for both editors. All offsets are UTF-16. Only the
// worker supplies symbols, diagnostics and navigation for a revision.
// @ts-check
/** @typedef {[number, number, string]} Span */
/** @typedef {{source: string, spans: Span[]}} Snapshot */

/** @param {string} source @param {Snapshot} [previous] @returns {Span[]} */
export function draft(source, previous) {
    if (previous?.source === source) return previous.spans;
    return codeSpans(source, previous, false);
}

const keywords = new Set((
    "use mod struct enum error type role impl cast act for in realm band as without with derives from via " +
    "infix my pub our lazy prefix suffix nullfix if case catch where elsif else rule true false"
).split(" "));
const types = new Set("str bool float rat frac int any never list opt array".split(" "));
const operators = new Set("fail return last next redo not and or".split(" "));
// These standard methods often appear without a call tail. A visible
// field declaration or a previously selected member takes precedence.
const standardMethods = new Set("show say list once".split(" "));
const declarations = new Map([
    ["struct", "type"], ["type", "type"], ["role", "type"],
    ["enum", "enum"], ["act", "event"], ["mod", "namespace"],
]);

// Only borrow the role of an *entire* name rediscovered in code. A pasted
// quote or comment can change the lexical region of the whole suffix.
// Both cursors advance monotonically, including across a replacement.
/** @param {string} source @param {Snapshot} old */
function previousPaint(source, old) {
    let left = 0, right = source.length, i = 0;
    const delta = old.source.length - right;
    while (left < right && source[left] === old.source[left]) left++;
    while (right > left && right + delta > left && source[right-1] === old.source[right+delta-1]) right--;
    /** @param {number} start @param {number} end */
    function name(start, end) {
        if (end >= left) {
            if (start <= right) return;
            start += delta;
            end += delta;
        }
        while (i < old.spans.length && old.spans[i][0] < start) i++;
        const span = old.spans[i];
        if (span && span[0] === start && span[1] === end &&
            !["string", "escape", "comment", "operator", "number", "regexp"].includes(span[2])) return span[2];
    }

    // A plain prose edit between tokens can leave even complex math and
    // fenced examples intact. Touching a delimiter or a token falls back
    // to the manuscript scan. Only retain the active tab's last answer.
    /** @param {number} start @param {Span[]} spans */
    function prose(start, spans) {
        if (left <= start || /[^\p{XID_Continue} \t]/u.test(source.slice(left,right)) ||
            /[^\p{XID_Continue} \t]/u.test(old.source.slice(left,right+delta))) return false;
        while (i < old.spans.length && old.spans[i][0] < start) i++;
        for (let j = i; j < old.spans.length && old.spans[j][0] <= right+delta; j++) {
            if (old.spans[j][1] >= left) return false;
        }
        for (; i < old.spans.length; i++) {
            const span = old.spans[i];
            spans.push(span[0] < left ? span : [span[0]-delta, span[1]-delta, span[2]]);
        }
        return true;
    }
    return {name, prose};
}

// A manuscript is mostly prose. Its dollar delimiters and inline code
// do not introduce references. A Yuami example gets fresh local names.
/** @param {string} source @param {number} start @param {Span[]} spans */
function manuscript(source, start, spans) {
    const mark = /^```[^\n]*|^#+|`[^`\n]*`|\\[\p{XID_Start}_]\p{XID_Continue}*[!?]?|\$\$?/gmu;
    mark.lastIndex = start;
    for (let match; (match = mark.exec(source));) {
        const text = match[0], at = match.index;
        if (text.startsWith("```")) {
            spans.push([at, at+3, "keyword"]);
            const body = mark.lastIndex;
            const fence = /^```/gm;
            fence.lastIndex = body;
            const close = fence.exec(source);
            const end = close?.index ?? source.length;
            if (/^```\s*(yu|yuami|yulang)(?:\s|$)/.test(text)) {
                for (const [a,b,kind] of codeSpans(source.slice(body,end), undefined, true)) {
                    spans.push([body+a,body+b,kind]);
                }
            } else if (end > body) {
                spans.push([body,end,"string"]);
            }
            if (!close) break;
            spans.push([end,end+3,"keyword"]);
            mark.lastIndex = end+3;
        } else if (text[0] === "\\") {
            spans.push([at, at+1, "keyword"], [at+1, mark.lastIndex, "function"]);
            if (source[mark.lastIndex] === ":") spans.push([mark.lastIndex, mark.lastIndex+1, "operator"]);
        } else {
            const kind = text[0] === "`" ? "string" : text[0] === "$" ? "operator" : "keyword";
            spans.push([at, mark.lastIndex, kind]);
        }
    }
}

/** @param {string} source @param {Snapshot|undefined} previous @param {boolean} example @returns {Span[]} */
function codeSpans(source, previous, example) {
    const prior = previous && previousPaint(source, previous);
    /** @type {Span[]} */
    const spans = [];
    const code = /[ \t]+|\r?\n[ \t]*|(?:\/\/|--)[^\r\n]*|\/\*|^\.\.\.(?=[ \t]*$)|"|['$&]?[_\p{XID_Start}]\p{XID_Continue}*[!?]?|\d+(?:\.\d+)?(?:[eE][+-]?\d+)?|::|->|&&|\.\.<?|[\s\S]/ymu;
    const quoted = /[^"\\%]+|\\(?:u\{[\da-fA-F]*\}?|[\s\S])?|%\{|["%]/yu;
    /** @type {number[]} */
    const interpolation = [];
    const next = /[ \t]*(::|->|=\s*\\|\S)/yu;
    /** @type {Map<string,string>} */
    const names = new Map();
    const methods = new Set();
    const fields = new Set();
    /** @type {{indent:number, name:string, previous:string|undefined}[]} */
    const parameters = [];
    let indent = 0, inString = false, before = "", last = "", binding = false, record = false;
    let act = -1, variant = false, infixAmp = false;
    // A parameter lasts through the more deeply indented lines. Remember
    // shadowed names so leaving a body takes one pop per binding.
    function parameter(/** @type {string} */ name) {
        parameters.push({indent, name, previous:names.get(name)});
        names.set(name, "parameter");
        return "parameter";
    }

    /** @param {string} text @param {string|undefined} after */
    function role(text, after) {
        const call = after === "(" || after === ":" ||
            !!after && /^["\d_$&\\[{\p{XID_Start}]/u.test(after);
        if (last === ".") {
            if (binding) methods.add(text);
            if (fields.has(text)) return "property";
            return methods.has(text) || standardMethods.has(text) || call ? "method" : "property";
        }
        if (keywords.has(text)) {
            if (text === "act") act = indent;
            if (text === "struct") record = true;
            return "keyword";
        }
        const declared = declarations.get(last);
        if (declared) {
            names.set(text, declared);
            return declared;
        }
        if (last === "my" || last === "our" || last === "pub") {
            binding = true;
            if (after === ".") return parameter(text);
            const lambda = after?.startsWith("=") && after.length > 1;
            const kind = after === ":" && act >= 0 ? "event" :
                (after !== ":" && call || lambda) ? "function" : "variable";
            names.set(text, kind);
            return kind;
        }
        if (text === "_") return binding && (last === ":" || last === "]") ? "type" : "variable";
        if (operators.has(text)) return "operator";
        if (variant) return last === ":" ? "variable" : parameter(text);
        if (last === "for" || last === "\\" || after === "->" && !types.has(text)) return parameter(text);
        if (binding && last !== ":" && last !== "[" && !types.has(text) && names.get(text) !== "type") {
            return parameter(text);
        }
        if (after === ":" && (record || last === "{" || last === ",")) {
            fields.add(text);
            return "property";
        }
        if (after === "::" || last === "use") return names.get(text) ?? "namespace";
        if (last === "::" && names.get(before) === "enum") return "enumMember";
        if (text === "any" && call && !binding) return "function";
        return names.get(text) ?? (types.has(text) ? "type" : call ? "function" : "variable");
    }

    for (let pos = 0; pos < source.length;) {
        const re = inString ? quoted : code;
        re.lastIndex = pos;
        const match = re.exec(source);
        if (!match) break;
        let start = pos;
        const text = match[0];
        pos = re.lastIndex;
        if (inString) {
            if (text === "%{") {
                inString = false;
                interpolation.push(0);
                spans.push([start, pos, "operator"]);
                last = "{";
            } else {
                spans.push([start, pos, text[0] === "\\" ? "escape" : "string"]);
                if (text === '"') inString = false;
            }
            continue;
        }
        if (!example && text === "...") {
            spans.push([start, pos, "keyword"]);
            if (!prior?.prose(pos, spans)) manuscript(source, pos, spans);
            break;
        }
        if (text.startsWith("//") || text.startsWith("--") || text === "/*") {
            if (!last && /^---[ \t]*$/.test(text)) {
                const close = /^---[ \t]*$/gm;
                close.lastIndex = pos;
                pos = close.exec(source) ? close.lastIndex : source.length;
            } else if (text === "/*") {
                const delimiters = /\/\*|\*\//g;
                delimiters.lastIndex = pos;
                for (let depth = 1; depth;) {
                    const part = delimiters.exec(source);
                    if (!part) { pos = source.length; break; }
                    pos = delimiters.lastIndex;
                    depth += part[0] === "/*" ? 1 : -1;
                }
            }
            spans.push([start, pos, "comment"]);
            continue;
        }
        if (text[0] === " " || text[0] === "\t") {
            if (!last) indent = text.length;
            continue;
        }
        if (text[0] === "\n" || text[0] === "\r") {
            indent = text.length - (text[0] === "\r" ? 2 : 1);
            variant = binding = record = false;
            last = before = "";
            continue;
        }
        if (!last) {
            while (parameters.length && parameters[parameters.length-1].indent >= indent) {
                const param = parameters[parameters.length-1];
                parameters.pop();
                if (param.previous) names.set(param.name, param.previous);
                else names.delete(param.name);
            }
            if (indent <= act) act = -1;
        }
        let kind;
        if (text === '"') {
            inString = true;
            kind = "string";
        } else if (text === "}" && interpolation.at(-1) === 0) {
            interpolation.pop();
            inString = true;
            kind = "operator";
        } else if (/^\d/.test(text)) {
            kind = "number";
        } else if (text.startsWith("'")) {
            kind = "typeParameter";
        } else if (/^[$&]?[_\p{XID_Start}]/u.test(text)) {
            const prefix = text[0] === "$" || text[0] === "&";
            const binary = text[0] === "&" && infixAmp && /[\p{XID_Continue})\]"}]$/u.test(last) &&
                !keywords.has(last) && !operators.has(last);
            if (prefix) {
                spans.push([start, start+1, binary ? "operator" : "sigil"]);
                start++;
            }
            next.lastIndex = pos;
            const predicted = role(binary ? text.slice(1) : text, next.exec(source)?.[1]);
            kind = prior?.name(start, pos) ?? predicted;
        } else {
            if (!last && text === ":") variant = true;
            if (text === "->") variant = false;
            if (text === "&" && last === "(" && before === "infix") infixAmp = true;
            if (text === "=" || text === ";") binding = false;
            if (text === "}") record = false;
            if (interpolation.length && (text === "{" || text === "}")) {
                interpolation[interpolation.length-1] += text === "{" ? 1 : -1;
            }
            if (/^[+*/=<>!&|$:\\%^-]/.test(text) || text.startsWith("..")) kind = "operator";
        }
        if (kind && (kind !== "variable" || start > match.index)) spans.push([start, pos, kind]);
        before = last;
        last = text;
    }
    return spans;
}
