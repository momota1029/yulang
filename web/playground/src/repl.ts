import { commandHighlight } from "./assist";
import type { Reply } from "./repl-worker";

const labels = {
    ja: {
        hint: "エディタの定義を使えます。エディタを編集するとセッションがリセットされます。",
        editorError: "エディタにエラーがあるため、定義を読み込まずに開始しました。",
        input: "式や定義を入力",
        example: "例　21 * 2",
        send: "送信",
        stop: "停止",
        reset: "リセット",
        keys: "Enter 送信 · Shift+Enter 改行 · ↑ 履歴",
        more: "続けて入力 · Esc 取り消し",
        busy: "実行中… 停止するとセッションがリセットされます。",
        stopped: "実行を停止し、REPL をリセットしました。",
        failed: "REPL をリセットしました。",
        help: [
            "例　my twice x = x + x",
            "　　twice 21",
            "",
            ":type 式　実行せずに型を表示（:t）",
            "{ … }　ブロックを実行",
            ":{ と :}　複数の定義をまとめて追加",
            ":cancel　入力中のブロックを取り消す",
            ":reset　エディタの状態に戻す",
            ":quit　REPL をリセットして実行結果に戻る",
            "",
            "字下げした定義は空行で確定します。",
            "毎回先頭から実行し、新しい出力だけを表示します。",
        ],
    },
    en: {
        hint: "Use definitions from the editor here. Editing the source resets the REPL.",
        editorError: "The editor code failed. The REPL started without its definitions.",
        input: "Enter an expression or definition",
        example: "e.g. 21 * 2",
        send: "Send",
        stop: "Stop",
        reset: "Reset",
        keys: "Enter send · Shift+Enter newline · ↑ history",
        more: "Continue typing · Esc to cancel",
        busy: "Running… Stopping resets the session.",
        stopped: "Execution stopped and the REPL was reset.",
        failed: "The REPL was reset.",
        help: [
            "Try  my twice x = x + x",
            "     twice 21",
            "",
            ":type expr   Show the type without running (also :t)",
            "{ … }        Run a local block",
            ":{ and :}    Add several definitions together",
            ":cancel      Discard the pending block",
            ":reset       Start again from the editor",
            ":quit        Reset the REPL and return to Eval",
            "",
            "Finish an indented definition with a blank line.",
            "Each entry reruns the script and shows only new output.",
        ],
    },
};

export function setupOutput(source: HTMLTextAreaElement) {
    const tabs = Array.from(document.querySelectorAll<HTMLButtonElement>("#output-tabs [role=tab]"));
    const pane = document.querySelector<HTMLElement>("#repl-pane")!;
    const log = document.querySelector<HTMLElement>("#repl-log")!;
    const hint = document.querySelector<HTMLElement>("#repl-hint")!;
    const editorError = document.querySelector<HTMLDetailsElement>("#repl-editor-error")!;
    const form = document.querySelector<HTMLFormElement>("#repl-form")!;
    const input = document.querySelector<HTMLTextAreaElement>("#repl-input")!;
    const submit = document.querySelector<HTMLButtonElement>("#repl-submit")!;
    const reset = document.querySelector<HTMLButtonElement>("#repl-reset")!;
    const help = document.querySelector<HTMLButtonElement>("#repl-help")!;
    const status = document.querySelector<HTMLElement>("#repl-status")!;
    const prompt = document.querySelector<HTMLElement>("#repl-prompt")!;
    let strings = labels.en;
    let worker: Worker | undefined;
    let continuing = false;
    const history: string[] = [];
    let cursor = 0;
    let draft = "";

    function select(tab: HTMLButtonElement) {
        for (const option of tabs) {
            const active = option === tab;
            option.setAttribute("aria-selected", String(active));
            option.tabIndex = active ? 0 : -1;
            document.getElementById(option.getAttribute("aria-controls")!)!.hidden = !active;
        }
        reset.hidden = pane.hidden;
        if (!pane.hidden) {
            resizeInput();
            log.scrollTop = log.scrollHeight;
        }
    }

    for (const [i, tab] of tabs.entries()) {
        tab.addEventListener("click", () => {
            select(tab);
            if (!pane.hidden) input.focus();
        });
        tab.addEventListener("keydown", event => {
            const next = {
                ArrowRight: (i + 1) % tabs.length,
                ArrowLeft: (i + tabs.length - 1) % tabs.length,
                Home: 0,
                End: tabs.length - 1,
            }[event.key];
            if (next === undefined) return;
            event.preventDefault();
            select(tabs[next]);
            tabs[next].focus();
        });
    }

    function controls() {
        const busy = input.readOnly;
        form.setAttribute("aria-busy", String(busy));
        prompt.textContent = continuing ? "..." : "yu>";
        status.textContent = busy ? strings.busy : continuing ? strings.more : strings.keys;
        submit.textContent = busy ? strings.stop : strings.send;
        submit.disabled = !busy && !input.value.trim();
        help.disabled = busy;
    }

    function resizeInput() {
        input.style.height = "auto";
        input.style.height = input.scrollHeight + "px";
    }

    function replaceInput(text: string) {
        input.value = text;
        resizeInput();
        input.scrollTop = input.scrollHeight;
        controls();
    }

    function clearInput() {
        continuing = false;
        cursor = history.length;
        draft = "";
        replaceInput("");
    }

    function restart() {
        worker?.terminate();
        worker = undefined;
        input.readOnly = false;
        hint.hidden = false;
        editorError.hidden = true;
        editorError.open = false;
        editorError.querySelector("pre")!.textContent = "";
        history.length = 0;
        log.replaceChildren();
        clearInput();
    }

    function append(code: string, text: string, error = false, tokens?: Reply["tokens"]) {
        const entry = document.createElement("div");
        entry.className = "repl-entry";
        if (code) {
            const command = document.createElement("pre");
            command.className = "repl-command";
            command.append(commandHighlight(code.trimEnd(), tokens));
            entry.append(command);
        }
        if (text) {
            const reply = document.createElement("pre");
            reply.className = error ? "repl-error" : "repl-value";
            reply.textContent = text.replace(/\n$/, "");
            entry.append(reply);
        }
        log.append(entry);
        log.scrollTop = log.scrollHeight;
    }

    function receive(reply: Reply) {
        input.readOnly = false;
        if (reply.kind === "failed") {
            restart();
            append("", reply.text + "\n" + strings.failed, true);
            return;
        }
        if (reply.editorError !== undefined) {
            hint.hidden = true;
            editorError.querySelector("pre")!.textContent = reply.editorError;
            editorError.hidden = false;
        }
        if (reply.kind === "more") {
            continuing = true;
            replaceInput(input.value + "\n");
            return;
        }
        const code = input.value;
        append(code, reply.text, reply.kind === "error", reply.tokens);
        if (code !== history.at(-1)) history.push(code);
        clearInput();
    }

    // This worker owns the accepted session. Stopping it cannot interrupt
    // editor analysis or invalidate the result of a normal Run.
    function session() {
        if (worker) return worker;
        const active = new Worker(new URL("./repl-worker.ts", import.meta.url), { type: "module" });
        worker = active;
        active.onmessage = ({ data }: MessageEvent<Reply>) => {
            if (active === worker) receive(data);
        };
        active.onerror = event => {
            if (active === worker) receive({ kind: "failed", text: event.message || "Worker error" });
        };
        return active;
    }

    function send() {
        input.focus();
        const line = input.value.trim();
        if (input.readOnly) {
            restart();
            append("", strings.stopped);
        } else if (!line || line === ":cancel" || (continuing && /\n[ \t]*:cancel$/.test(line))) {
            clearInput();
        } else if (line === ":reset") {
            restart();
        } else if (line === ":quit" || line === ":q") {
            restart();
            select(tabs[0]);
            tabs[0].focus();
        } else if (line === ":help" || line === ":?") {
            receive({ kind: "done", text: strings.help.join("\n") });
        } else {
            input.readOnly = true;
            controls();
            try {
                session().postMessage({ source: source.value, input: input.value });
            } catch (error) {
                receive({ kind: "failed", text: String(error) });
            }
        }
    }

    form.addEventListener("submit", event => {
        event.preventDefault();
        send();
    });
    input.addEventListener("input", () => {
        cursor = history.length;
        if (!input.value) continuing = false;
        resizeInput();
        controls();
    });
    input.addEventListener("keydown", event => {
        if (event.isComposing || event.keyCode === 229 || event.shiftKey) return;
        if (event.key === "Escape") {
            event.preventDefault();
            if (input.readOnly) send();
            else clearInput();
        } else if (event.key === "Enter") {
            event.preventDefault();
            if (!event.repeat && !input.readOnly) send();
        } else if (!input.readOnly && !continuing && !event.ctrlKey && !event.metaKey && !event.altKey
            && input.selectionStart === input.selectionEnd) {
            if (event.key === "ArrowUp" && cursor > 0
                && !input.value.slice(0, input.selectionStart).includes("\n")) {
                event.preventDefault();
                if (cursor === history.length) draft = input.value;
                replaceInput(history[--cursor]);
            } else if (event.key === "ArrowDown" && cursor < history.length
                && !input.value.slice(input.selectionEnd).includes("\n")) {
                event.preventDefault();
                replaceInput(history[++cursor] ?? draft);
            }
        }
    });
    reset.addEventListener("click", () => {
        restart();
        input.focus();
    });
    help.addEventListener("click", () => {
        append(":help", strings.help.join("\n"));
        input.focus();
    });

    return {
        showResult: () => select(tabs[0]),
        sourceChanged() {
            if (worker || input.value || log.childElementCount) restart();
        },
        language(lang: keyof typeof labels) {
            strings = labels[lang];
            hint.textContent = strings.hint;
            editorError.querySelector("summary")!.textContent = strings.editorError;
            input.placeholder = strings.example;
            input.setAttribute("aria-label", strings.input);
            reset.textContent = strings.reset;
            controls();
        },
    };
}
