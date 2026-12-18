// Offsets in the shared analysis are UTF-8 bytes. Convert each revision
// once before touching DOM selections or slicing JavaScript strings.
type Span = {start:number; end:number};
type Token = {kind:string; range:Span; symbol:number|null; declaration:boolean};
type Binding = {name:string; ty:string|null; kind:string; scope:Span; range:Span};
type Problem = {range:Span; message:string};
export type Analysis = {files:{tokens:Token[]; problems:Problem[]}[]; symbols:Binding[]};

function coordinates(text:string, result:Analysis) {
    const table = new Uint32Array(text.length * 3 + 1);
    let bytes = 0, units = 0;
    for (const c of text) {
        const n = c.codePointAt(0)!;
        bytes += n < 128 ? 1 : n < 2048 ? 2 : n < 65536 ? 3 : 4;
        units += c.length;
        table[bytes] = units;
    }
    const convert = (s:Span) => { s.start = table[s.start]; s.end = table[s.end]; };
    const {tokens, problems} = result.files[0];
    for (const t of tokens) convert(t.range);
    for (const p of problems) convert(p.range);
    for (const s of result.symbols) { convert(s.range); convert(s.scope); }
}

export function assistance(input:HTMLTextAreaElement, target:HTMLElement, sync:()=>void,
    request:(revision:number, memberStart?:number)=>void) {
    const status = document.querySelector<HTMLButtonElement>("#inspection")!;
    const list = document.querySelector<HTMLElement>("#suggestions")!;
    let revision = 0, timer = 0, current:Analysis|undefined;
    let pending: string|undefined;
    let memberRequest:{start:number;offset:number;end:number}|undefined;
    let selected = 0;
    function binding() {
        const pos = input.selectionStart;
        const match = current?.files[0].tokens.find(t => t.symbol != null && t.range.start <= pos && pos <= t.range.end);
        return match?.symbol == null ? undefined : current?.symbols[match.symbol];
    }
    function update() {
        const b = binding(), p = current?.files[0].problems[0];
        status.textContent = p?.message ?? (b ? b.name + (b.ty ? ": " + b.ty : " · " + b.kind) : "");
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
        if (input.value.slice(Math.max(0,start-2),start) === "::") {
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
    status.onclick = () => select(current?.files[0].problems[0]?.range ?? binding()?.range);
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
        change() {
            current = undefined;
            hide();
            update();
            const id = ++revision;
            delete target.dataset.analyzed;
            clearTimeout(timer);
            timer = window.setTimeout(()=>request(id),150);
        },
        render() {
            if (!current) return false;
            const source = input.value, file = current.files[0];
            const fragment = document.createDocumentFragment();
            let cursor = 0;
            for (const token of file.tokens) {
                const {start,end} = token.range;
                fragment.append(source.slice(cursor,start));
                const span = document.createElement("span");
                span.className = "tok tok-" + token.kind;
                if (file.problems.some(p=>p.range.start<end && p.range.end>start)) span.classList.add("issue");
                span.dataset.start = String(start);
                span.textContent = source.slice(start,end);
                fragment.append(span);
                cursor = end;
            }
            fragment.append(source.slice(cursor),source.endsWith("\n")?" ":"");
            target.replaceChildren(fragment);
            target.dataset.analyzed = String(revision);
            return true;
        },
        members(id:number, byteStart:number, names:string[]) {
            if (id !== revision || !memberRequest) return;
            const {start,offset,end} = memberRequest;
            if (input.selectionStart !== offset || input.selectionEnd !== end ||
                new TextEncoder().encode(input.value.slice(0,start)).length !== byteStart) return;
            memberRequest = undefined;
            const prefix = input.value.slice(start,offset);
            show(start,names.filter(name=>name.startsWith(prefix)).map(name=>({name})));
        },
        receive(id:number, result:Analysis) {
            if (revision !== id) return;
            coordinates(input.value,result);
            current = result;
            this.render();
            sync();
            update();
            if (pending==="complete") complete();
            else if (pending==="jump") select(binding()?.range);
            pending = undefined;
        },
    };
}
