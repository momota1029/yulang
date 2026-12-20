import {initSync,Surface} from "yumark-surface";
import wasm from "yumark-wasm";
import {paperEditor} from "../../../web/playground/preview/paper-edit.js";
import {paperMotion} from "../../../web/playground/preview/paper-motion.js";
import {paperSurface} from "../../../web/playground/preview/paper-draft.js";

const encoder = new TextEncoder(), decoder = new TextDecoder();
const byte = (text,i) => encoder.encode(text.slice(0,i)).length;

// Diff at Unicode scalar boundaries, including when two emoji share
// their first UTF-16 code unit. A burst of keystrokes gets one undo stop.
function spliceText(old, value) {
    if (old === value) return;
    let start = 0, a = old.length, b = value.length;
    while (start < a && start < b && old[start] === value[start]) ++start;
    if (start && /[\uD800-\uDBFF]/.test(old[start-1])) --start;
    while (a > start && b > start && old[a-1] === value[b-1]) { --a; --b; }
    if (a < old.length && /[\uDC00-\uDFFF]/.test(old[a])) { ++a; ++b; }
    return {start:byte(old,start),end:byte(old,a),text:value.slice(start,b)};
}

export function typing({source,desk,layer,current,paint,send,help,conflict}) {
    initSync({module:wasm});
    const files = Object.create(null);
    const {project,surface} = paperSurface(Surface,files);
    let session, local, timer, inflight, seq = 0, previous, save = false, composing = false;
    const visible = () => local || current();
    const motion = paperMotion(surface);
    const editor = paperEditor({
        source,desk,layer,button:document.createElement("button"),motion,
        current:() => session && visible(), active:() => session?.file,
        go(name,range) {
            if (name !== session.file) return;
            const bytes = encoder.encode(source.value);
            const at = n => decoder.decode(bytes.subarray(0,n)).length;
            source.focus({preventScroll:true});
            source.setSelectionRange(at(range.start),at(range.end));
        },
        update:() => schedule(0),
        leave(spell) {
            if (!spell) return source.blur();
            editor.reset();
            source.setSelectionRange(spell.end,spell.end);
            redraw();
        },
    });
    function dirty() {
        return Boolean(session && (composing || inflight || session.text !== source.value));
    }
    function schedule(delay) {
        if (!session || composing) return;
        clearTimeout(timer);
        timer = setTimeout(flush,delay);
    }
    function flush() {
        if (!session || composing || inflight) return;
        const value = source.value, spell = editor.spelling();
        const edit = spliceText(session.text,value);
        const reveal = spell && {start:byte(value,spell.start),end:byte(value,spell.end)};
        const key = JSON.stringify(reveal);
        if (!edit && key === session.key && !save) return;
        inflight = {seq:++seq,value,key};
        send({kind:"sync",token:session.token,revision:session.revision,seq,edit,reveal,save});
        save = false;
        help();
    }
    function close(restore = false) {
        clearTimeout(timer);
        if (!session) return;
        if (restore && session.key) {
            send({kind:"sync",token:session.token,revision:session.revision,seq:++seq});
        }
        delete files[session.file];
        session = local = inflight = undefined;
        save = composing = false;
        editor.toggle(false);
        source.value = "";
        source.blur();
    }
    function interrupt() {
        if (!session) return;
        const lost = spliceText(session.text,source.value);
        close();
        if (lost) conflict(lost.text);
    }
    function acknowledge(msg) {
        if (!session || msg.token !== session.token || msg.seq !== inflight?.seq) return false;
        if (!msg.ok) {
            interrupt();
            return true;
        }
        Object.assign(session,{revision:msg.revision,text:inflight.value,key:inflight.key});
        inflight = undefined;
        schedule(0);
        return true;
    }
    function open(msg) {
        close();
        session = msg;
        previous = source.value = files[msg.file] = msg.text;
        source.setSelectionRange(0,0);
        editor.toggle(true);
    }
    function redraw() {
        if (!session) return;
        editor.paint();
        const caret = layer.querySelector(".paper-caret");
        if (!caret) return;
        const box = caret.getBoundingClientRect();
        // Anchor the native IME candidate window at the paper caret.
        source.style.left = box.left+"px";
        source.style.top = box.top+"px";
        source.style.fontSize = Math.max(12,box.height)+"px";
    }
    function input() {
        if (!session) return;
        const value = source.value;
        if (previous !== value) {
            editor.input(previous);
            const frame = visible();
            if (frame) local = project(frame, session.file, previous, value, source.selectionEnd,
                editor.spelling(), editor.cursor());
            previous = files[session.file] = value;
            paint();
            help();
        }
        schedule(75);
    }
    source.addEventListener("input",input);
    source.addEventListener("compositionstart",() => { composing = true; });
    source.addEventListener("compositionend",() => { composing = false; input(); });
    source.addEventListener("blur",flush);
    source.addEventListener("keydown",e => {
        if (e.isComposing || composing || !session) return;
        if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "s") {
            e.preventDefault();
            save = true;
            flush();
        }
    });
    return {
        visible, dirty, open, acknowledge, close, interrupt, redraw,
        reflow(msg) {
            if (!session || msg.token !== session.token || session.revision !== msg.revision ||
                composing || inflight || session.text !== source.value || !editor.spelling()) return;
            const frame = current(), view = JSON.parse(msg.view);
            const page = view.first, index = page - frame.first;
            if (index < 0 || index >= frame.pages.length) return;
            const pages = frame.pages.slice();
            pages[index] = view.pages[0];
            const entries = visible().map.entries.filter(e => e.placement.page !== page);
            entries.push(...view.map.entries);
            entries.sort((a,b) => a.placement.page-b.placement.page);
            local = {...frame,pages,map:{file:frame.map.file,entries}};
            paint();
        },
        accepted(frame) {
            if (session && session.revision === frame.revision && !inflight &&
                !composing && session.text === source.value) local = undefined;
        },
        hit(page,x,y) {
            const frame = visible();
            return frame && surface(frame).hit(page,x,y);
        },
        choose(index,x,extend) {
            const frame = visible(), hit = frame.map.entries[index];
            if (!hit || (hit.file || frame.map.file) !== session?.file) return false;
            editor.click(frame,hit,x,extend);
            return true;
        },
    };
}
