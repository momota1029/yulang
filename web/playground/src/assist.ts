import { colors, highlight, type Color } from "./highlight";
import { draft } from "../preview/colors.js";

// Offsets in the shared analysis are UTF-8 bytes. Convert each revision
// once before touching DOM selections or slicing JavaScript strings.
type Span = {start:number; end:number};
type Token = {kind:string; range:Span; symbol:number|null; declaration:boolean; sigil?:boolean; selected?:string};
export type Member = {name:string; ty:string};
type Binding = {name:string; ty:string|null; kind:string; scope:Span; range:Span};
type Problem = {range:Span; message:string};
export type Analysis = {files:{tokens:Token[]; problems:Problem[]; selections?:Record<number,string>}[]; symbols:Binding[]};

function offsets(text:string) {
    const table = new Uint32Array(text.length * 3 + 1);
    let bytes = 0, units = 0;
    for (const c of text) {
        const n = c.codePointAt(0)!;
        bytes += n < 128 ? 1 : n < 2048 ? 2 : n < 65536 ? 3 : 4;
        units += c.length;
        table[bytes] = units;
    }
    return (s:Span) => { s.start = table[s.start]; s.end = table[s.end]; };
}

function coordinates(text:string, result:Analysis) {
    const convert = offsets(text);
    const {tokens, problems, selections} = result.files[0];
    for (const t of tokens) {
        t.selected = selections?.[t.range.start];
        convert(t.range);
    }
    for (const p of problems) convert(p.range);
    for (const s of result.symbols) { convert(s.range); convert(s.scope); }
}

export function commandHighlight(source:string, tokens?:Token[]) {
    if (!tokens) return highlight(source, draft(source));
    const convert = offsets(source);
    for (const t of tokens) convert(t.range);
    return highlight(source, colors(tokens));
}

export function assistance(input:HTMLTextAreaElement, target:HTMLElement, sync:()=>void,
    request:(revision:number, memberStart?:number)=>void) {
    const status = document.querySelector<HTMLButtonElement>("#inspection")!;
    const list = document.querySelector<HTMLElement>("#suggestions")!;
    let revision = 0, timer = 0, current:Analysis|undefined;
    let last:{source:string; spans:Color[]}|undefined;
    let pending: string|undefined;
    let memberRequest:{start:number;offset:number;end:number}|undefined;
    let selected = 0, problem = -1;
    function binding() {
        const pos = input.selectionStart;
        const match = current?.files[0].tokens.find(t => t.symbol != null && t.range.start <= pos && pos <= t.range.end);
        return match?.symbol == null ? undefined : current?.symbols[match.symbol];
    }
    function update() {
        const problems = current?.files[0].problems ?? [];
        const i = Math.max(0,problem), p = problems[i];
        const pos = input.selectionStart;
        const member = current?.files[0].tokens.find(t => t.selected && t.range.start <= pos && pos <= t.range.end);
        const b = p || member ? undefined : binding();
        const count = problems.length > 1 ? (i+1)+"/"+problems.length+" · " : "";
        status.textContent = p ? count+p.message :
            member ? input.value.slice(member.range.start,member.range.end) + ": " + member.selected :
            b ? b.name + (b.ty ? ": " + b.ty : " · " + b.kind) : "";
        status.title = status.textContent;
        status.classList.toggle("problem", !!p);
        status.disabled = !p && !b;
    }
    function select(range?:Span) {
        if (!range) return;
        input.focus();
        input.setSelectionRange(range.start,range.end);
        const area = input.parentElement!;
        const line = input.value.slice(0,range.start).split("\n").length - 1;
        area.scrollTop = line * parseFloat(getComputedStyle(input).lineHeight) - area.clientHeight/3;
        const span = target.querySelector<HTMLElement>('[data-start="'+range.start+'"]');
        if (span) area.scrollLeft = span.offsetLeft - area.clientWidth/3;
        update();
    }
    function hide() {
        pending = undefined;
        memberRequest = undefined;
        list.hidden = true;
        list.replaceChildren();
    }
    function complete() {
        hide();
        const offset = input.selectionStart;
        const prefix = input.value.slice(0,offset).match(/[\p{L}\p{M}\p{N}_]*$/u)![0];
        const start = offset-prefix.length;
        const before = input.value.slice(Math.max(0,start-2),start);
        if (before.endsWith(".") || before === "::" || before.endsWith("\\") || before === "]:") {
            memberRequest = {start, offset, end:input.selectionEnd};
            request(revision,new TextEncoder().encode(input.value.slice(0,start)).length);
            return;
        }
        if (!current) { pending = "complete"; return; }
        const seen = new Set<string>();
        const matches: Binding[] = [];
        for (const b of current.symbols.slice().sort((a,b)=>b.scope.start-a.scope.start)) {
            if (b.scope.start > offset || b.scope.end < offset || !b.name.startsWith(prefix) || seen.has(b.name)) continue;
            seen.add(b.name);
            matches.push(b);
        }
        show(start,matches);
    }
    function show(start:number, matches:{name:string; ty?:string|null}[]) {
        for (const b of matches) {
            const row = document.createElement("button");
            row.type = "button";
            row.textContent = b.name + (b.ty ? "  ·  " + b.ty : "");
            row.onmousedown = e => e.preventDefault();
            row.onclick = () => {
                const end = input.selectionEnd;
                const suffix = input.value.slice(end).match(/^[\p{L}\p{M}\p{N}_]*/u)![0];
                const stop = input.selectionStart === end ? end + suffix.length : end;
                input.setRangeText(b.name,start,stop,"end");
                input.focus();
                input.dispatchEvent(new Event("input",{bubbles:true}));
            };
            list.append(row);
        }
        list.hidden = !list.childElementCount;
        selected = 0;
        choose();
    }
    function choose() {
        for (const [i,button] of Array.from(list.children).entries()) {
            button.classList.toggle("active",i===selected);
            if (i===selected) button.scrollIntoView({block:"nearest"});
        }
    }
    status.onclick = () => {
        const problems = current?.files[0].problems;
        if (!problems?.length) return select(binding()?.range);
        problem = (problem+1) % problems.length;
        select(problems[problem].range);
    };
    input.addEventListener("selectionchange", update);
    input.addEventListener("blur",hide);
    input.addEventListener("pointerdown",hide);
    input.addEventListener("keydown", e => {
        if (e.isComposing) return;
        if (e.key === "F12") {
            e.preventDefault();
            if (current) select(binding()?.range); else pending = "jump";
        } else if ((e.ctrlKey || e.metaKey) && e.code === "Space") {
            e.preventDefault();
            complete();
        } else if (!list.hidden) {
            if (["ArrowDown","ArrowUp"].includes(e.key)) {
                e.preventDefault();
                const n = list.childElementCount;
                selected = (selected + (e.key==="ArrowDown"?1:-1) + n) % n;
                choose();
            } else if (e.key==="Enter" || e.key==="Tab") {
                e.preventDefault();
                (list.children[selected] as HTMLButtonElement).click();
            } else hide();
        }
    });
    return {
        select,
        change(newFile = false) {
            if (newFile) last = undefined;
            current = undefined;
            problem = -1;
            hide();
            update();
            const id = ++revision;
            delete target.dataset.analyzed;
            clearTimeout(timer);
            timer = window.setTimeout(()=>request(id),150);
        },
        render() {
            const source = input.value;
            if (current && last) {
                target.replaceChildren(highlight(source,last.spans,current.files[0].problems));
                target.dataset.analyzed = String(revision);
            } else {
                target.replaceChildren(highlight(source,draft(source,last)));
            }
        },
        members(id:number, byteStart:number, names:(string|Member)[]) {
            if (id !== revision || !memberRequest) return;
            const {start,offset,end} = memberRequest;
            if (input.selectionStart !== offset || input.selectionEnd !== end ||
                new TextEncoder().encode(input.value.slice(0,start)).length !== byteStart) return;
            memberRequest = undefined;
            const prefix = input.value.slice(start,offset);
            show(start,names.map(item=>typeof item === "string" ? {name:item} : item)
                .filter(item=>item.name.startsWith(prefix)));
        },
        receive(id:number, result:Analysis) {
            if (revision !== id) return;
            coordinates(input.value,result);
            current = result;
            last = {source:input.value, spans:colors(result.files[0].tokens)};
            this.render();
            sync();
            update();
            if (pending==="complete") complete();
            else if (pending==="jump") select(binding()?.range);
            pending = undefined;
        },
    };
}
