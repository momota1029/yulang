import { examples, type Category, type CategoryFilter } from "./examples";
import { assistance, type Analysis, type Member } from "./assist";
import { setupOutput } from "./repl";
import { renderDiagnosticSourceFrame, renderRelatedDiagnostics } from "./diagnostic";
import type { Response } from "./response";
import "./style.css";

type Lang = "ja" | "en";

type ThemeChoice = "system" | "light" | "dark";

type ResolvedTheme = "light" | "dark";

type MessageKey =
    | "run"
    | "stop"
    | "spec"
    | "running"
    | "result"
    | "types"
    | "output"
    | "examples"
    | "edited"
    | "restoreExample"
    | "discardEdits"
    | "exampleSearchPlaceholder"
    | "exampleSearchAria"
    | "exampleCategoriesAria"
    | "allExamples"
    | "noMatchingExamples"
    | "noOutput"
    | "noExportedTypes"
    | "unavailable"
    | "notRunYet"
    | "resultLine"
    | "themeSystem"
    | "themeLight"
    | "themeDark";

const messages: Record<Lang, Record<MessageKey, string>> = {
    ja: {
        run: "実行",
        stop: "停止",
        spec: "仕様",
        running: "実行中",
        result: "実行結果",
        types: "型",
        output: "出力",
        examples: "例",
        edited: "編集中",
        restoreExample: "元の例に戻す",
        discardEdits: "この例の変更を破棄して、元のコードに戻しますか？",
        exampleSearchPlaceholder: "例を検索",
        exampleSearchAria: "例を名前で検索",
        exampleCategoriesAria: "例のカテゴリ",
        allExamples: "すべて",
        noMatchingExamples: "条件に合う例はありません。",
        noOutput: "(出力なし)",
        noExportedTypes: "(表示できる公開型なし)",
        unavailable: "(型の表示は未対応)",
        notRunYet: "実行すると結果がここに表示されます。",
        resultLine: "評価",
        themeSystem: "自動",
        themeLight: "ライト",
        themeDark: "ダーク",
    },
    en: {
        run: "Run",
        stop: "Stop",
        spec: "Specification",
        running: "Running",
        result: "Eval",
        types: "Types",
        output: "Output",
        examples: "Examples",
        edited: "edited",
        restoreExample: "Restore example",
        discardEdits: "Discard your changes to this example and restore the original code?",
        exampleSearchPlaceholder: "Search examples",
        exampleSearchAria: "Search examples by name",
        exampleCategoriesAria: "Example categories",
        allExamples: "All",
        noMatchingExamples: "No examples match these filters.",
        noOutput: "(no output)",
        noExportedTypes: "(no public types to display)",
        unavailable: "(type display unavailable)",
        notRunYet: "Run the program to show results here.",
        resultLine: "Eval",
        themeSystem: "Auto",
        themeLight: "Light",
        themeDark: "Dark",
    },
};

const CATEGORY_LABELS: Record<Category, Record<Lang, string>> = {
    basics: { ja: "基礎", en: "Basics" },
    data: { ja: "データ", en: "Data" },
    control: { ja: "制御構造", en: "Control Flow" },
    effects: { ja: "エフェクト", en: "Effects" },
    io: { ja: "IO・設定", en: "I/O & Config" },
    errors: { ja: "エラー例", en: "Error Examples" },
};

const categories: readonly Category[] = [
    "basics",
    "data",
    "control",
    "effects",
    "io",
    "errors",
];

const sourceInput = requireElement<HTMLTextAreaElement>("#source");
const runButton = requireElement<HTMLButtonElement>("#run-button");
const restoreButton = requireElement<HTMLButtonElement>("#restore-example");
const firstEdit = requireElement<HTMLElement>("#first-edit");
const editPrompt = requireElement<HTMLElement>("#edit-prompt");
const applyEdit = requireElement<HTMLButtonElement>("#select-edit");
const result = requireElement<HTMLPreElement>("#result");
const types = requireElement<HTMLPreElement>("#types");
const exampleSearch = requireElement<HTMLInputElement>("#example-search");
const exampleCategoryButtons = requireElement<HTMLDivElement>(
    "#example-category-buttons",
);
const exampleButtons = requireElement<HTMLDivElement>("#example-buttons");
const exampleEmpty = requireElement<HTMLParagraphElement>("#example-empty");
const editorSurface = requireElement<HTMLDivElement>(".editor-surface");
const editorHighlight = requireElement<HTMLPreElement>("#editor-highlight");
const editorHighlightContent = requireElement<HTMLElement>(
    "#editor-highlight-content",
);
const languageButtons = document.querySelectorAll<HTMLButtonElement>(
    "[data-language-choice]",
);
const themeButtons = document.querySelectorAll<HTMLButtonElement>(
    "[data-theme-choice]",
);
const themeMediaQuery =
    typeof window.matchMedia === "function"
        ? window.matchMedia("(prefers-color-scheme: dark)")
        : undefined;
const translatableNodes = document.querySelectorAll<HTMLElement>("[data-i18n]");
const translatableAriaNodes =
    document.querySelectorAll<HTMLElement>("[data-i18n-aria]");
let pendingRenderColor = 0;
// Only changed sources live in this tab's memory. An empty draft is intentional.
const drafts = new Map<number, string>();
let activeExampleIndex = 0;
let activeExampleCategory: CategoryFilter = "all";
let exampleSearchQuery = "";
let activeLang = resolveInitialLang();
let activeTheme: ThemeChoice = resolveInitialTheme();
let worker: Worker | undefined;
let isRunning = false;
let latestRun: { output: Response; source: string } | undefined;
const outputTabs = setupOutput(sourceInput);

const assist = assistance(sourceInput, editorHighlightContent, syncEditorLayout, (revision,memberStart) => {
    try {
        getWorker().postMessage({revision, memberStart, source:sourceInput.value});
    } catch { /* Lexical highlighting remains available offline. */ }
});

setupModes();
setupI18n();
setupTheme();
setupExampleButtons();
loadExample(0);

sourceInput.addEventListener("input", () => {
    const edited = drafts.has(activeExampleIndex);
    const source = sourceInput.value;
    if (source === examples[activeExampleIndex].source) drafts.delete(activeExampleIndex);
    else drafts.set(activeExampleIndex, source);
    if (edited !== drafts.has(activeExampleIndex)) updateExampleButtonState();
    outputTabs.sourceChanged();
    invalidateRun();
    assist.change();
    scheduleRenderColor();
});
sourceInput.addEventListener("scroll", keepSourceScrollAtOrigin);
sourceInput.addEventListener("keydown", (event) => {
    if ((event.metaKey || event.ctrlKey) && event.key === "Enter" && !event.isComposing) {
        event.preventDefault();
        runSource();
    }
});
window.addEventListener("resize", syncEditorLayout);
runButton.addEventListener("click", () => isRunning ? invalidateRun() : runSource());

function invalidateRun(): void {
    if (isRunning) {
        worker?.terminate();
        worker = undefined;
        isRunning = false;
        updateRunButton();
    }
    if (latestRun || result.hasAttribute("aria-busy")) {
        latestRun = undefined;
        renderNotRunYet();
    }
}

function runSource(): void {
    invalidateRun();
    outputTabs.showResult();
    const source = sourceInput.value;
    renderColor();
    showRunLoading();
    try {
        getWorker().postMessage({source});
    } catch (error) {
        finish(source, {failed: String(error)});
    }
}

function getWorker(): Worker {
    if (worker) return worker;
    const active = worker = new Worker(new URL("./run-worker.ts", import.meta.url), {type:"module"});
    function failed(message:string) {
        if (active !== worker) return;
        active.terminate();
        worker = undefined;
        if (isRunning) finish(sourceInput.value,{failed:message});
    }
    active.onmessage = ({data}: MessageEvent<Response | {revision:number; analysis:Analysis}
        | {revision:number; memberStart:number; names:(string|Member)[]}>) => {
        if (active !== worker) return;
        if ("memberStart" in data) assist.members(data.revision,data.memberStart,data.names);
        else if ("revision" in data) assist.receive(data.revision,data.analysis);
        else if (data.failed) failed(data.failed);
        else finish(sourceInput.value,data);
    };
    active.onerror = event => failed(event.message || "Worker error");
    return active;
}

function finish(source: string, output: Response): void {
    isRunning = false;
    latestRun = { source, output };
    updateRunButton();
    renderRunOutput();
}

function renderRunOutput(): void {
    if (!latestRun || isRunning) return;
    const {source, output} = latestRun;
    for (const pane of [result, types]) {
        pane.classList.remove("is-loading");
        pane.removeAttribute("aria-busy");
        pane.classList.toggle("is-error", !!output.failed || !!output.error);
        pane.replaceChildren();
    }
    if (output.failed !== undefined) {
        result.textContent = output.failed;
        types.textContent = t("unavailable");
        return;
    }
    if (output.error) {
        types.textContent = t("unavailable");
        const { start, end, message, hint, related } = output.error;
        result.textContent = output.stdout + message;
        if (start !== null && end !== null) {
            result.append(renderDiagnosticSourceFrame(source, start, end, activeLang, assist.select));
        }
        if (hint) {
            result.append(document.createTextNode("\n" + hint));
        }
        if (related?.length) {
            result.append(renderRelatedDiagnostics(source, related, activeLang, assist.select));
        }
        return;
    }
    const parts = output.stdout.length ? [output.stdout.replace(/\n$/, "")] : [];
    // A top-level statement such as `x.say` evaluates to `()`; listing those
    // only repeats what stdout already shows, so unit results are left out.
    const roots = output.roots.filter((value) => value !== "()");
    roots.forEach((value, index) => {
        const number = roots.length > 1 ? " " + (index + 1) : "";
        parts.push(t("resultLine") + number + ": " + value);
    });
    result.textContent = parts.length ? parts.join("\n") : t("noOutput");
    types.textContent = output.types.length
        ? output.types.map(([name, ty]) => name + ": " + (ty ?? t("unavailable"))).join("\n")
        : t("noExportedTypes");
    console.debug("Yuami", {cached: output.cached, replayed: output.replayed, workerMs: output.workerMs});
}
function setupModes(): void {
    const tabs = Array.from(document.querySelectorAll<HTMLButtonElement>(".modes [role=tab]"));
    const preview = requireElement<HTMLIFrameElement>("#yumark");
    for (const tab of tabs) {
        tab.addEventListener("click", () => {
            const isMark = tab.id === "mark-tab";
            for (const option of tabs) {
                const chosen = option === tab;
                option.setAttribute("aria-selected", String(chosen));
                option.tabIndex = chosen ? 0 : -1;
                requireElement<HTMLElement>("#" + option.getAttribute("aria-controls")).hidden = !chosen;
            }
            document.title = isMark ? "Yumark Playground" : "Yuami Playground";
            // Keep both editors alive when switching. In particular the first
            // page visit must not fetch the typesetter, fonts or manuscript.
            if (isMark && !preview.hasAttribute("src")) preview.src = "./yumark/index.html";
            if (!isMark) syncEditorLayout();
        });
        tab.addEventListener("keydown", event => {
            if (!["ArrowRight", "ArrowLeft", "Home", "End"].includes(event.key)) return;
            event.preventDefault();
            const next = event.key === "Home" ? tabs[0] : event.key === "End"
                ? tabs[tabs.length - 1] : tabs.find(item => item !== tab)!;
            next.focus();
        });
    }
}

function setupI18n(): void {
    languageButtons.forEach((button) => {
        const lang = button.dataset.languageChoice;
        if (lang !== "ja" && lang !== "en") {
            return;
        }
        button.addEventListener("click", () => {
            setLanguage(lang);
        });
    });
    applyLanguage();
}

function setupTheme(): void {
    themeButtons.forEach((button) => {
        const choice = button.dataset.themeChoice;
        if (!isThemeChoice(choice)) {
            return;
        }
        button.addEventListener("click", () => {
            setTheme(choice);
        });
    });
    applyTheme();
    if (themeMediaQuery) {
        const onChange = () => {
            if (activeTheme === "system") {
                applyTheme();
            }
        };
        if (typeof themeMediaQuery.addEventListener === "function") {
            themeMediaQuery.addEventListener("change", onChange);
        } else if (
            typeof (
                themeMediaQuery as MediaQueryList & {
                    addListener?: (handler: () => void) => void;
                }
            ).addListener === "function"
        ) {
            (
                themeMediaQuery as MediaQueryList & {
                    addListener: (handler: () => void) => void;
                }
            ).addListener(onChange);
        }
    }
}

function setTheme(choice: ThemeChoice): void {
    if (activeTheme === choice) {
        return;
    }
    activeTheme = choice;
    try {
        localStorage.setItem("yulang-playground-theme", choice);
    } catch (error) {
        console.warn("Yuami theme persistence failed", error);
    }
    applyTheme();
}

function applyTheme(): void {
    const resolved = resolveTheme(activeTheme);
    document.documentElement.dataset.theme = activeTheme;
    document.documentElement.dataset.resolvedTheme = resolved;
    themeButtons.forEach((button) => {
        const choice = button.dataset.themeChoice;
        const isActive = choice === activeTheme;
        button.classList.toggle("is-active", isActive);
        button.setAttribute("aria-pressed", String(isActive));
    });
}

function resolveTheme(choice: ThemeChoice): ResolvedTheme {
    if (choice === "system") {
        return themeMediaQuery?.matches ? "dark" : "light";
    }
    return choice;
}

function preference(name: "theme" | "lang"): string | null {
    try {
        return localStorage.getItem("yulang-playground-" + name);
    } catch {
        return null;
    }
}

function resolveInitialTheme(): ThemeChoice {
    const stored = preference("theme");
    return isThemeChoice(stored) ? stored : "system";
}

function isThemeChoice(value: unknown): value is ThemeChoice {
    return value === "system" || value === "light" || value === "dark";
}

function setLanguage(lang: Lang): void {
    if (activeLang === lang) {
        return;
    }
    activeLang = lang;
    try {
        localStorage.setItem("yulang-playground-lang", lang);
    } catch (error) {
        console.warn("Yuami language persistence failed", error);
    }
    applyLanguage();
    renderExamplePicker();
    renderRunOutput();
}

function applyLanguage(): void {
    outputTabs.language(activeLang);
    document.documentElement.lang = activeLang;
    document.documentElement.dataset.lang = activeLang;
    translatableNodes.forEach((node) => {
        const key = node.dataset.i18n;
        if (isMessageKey(key)) {
            node.textContent = t(key);
        }
    });
    translatableAriaNodes.forEach((node) => {
        const key = node.dataset.i18nAria;
        if (isMessageKey(key)) {
            node.setAttribute("aria-label", t(key));
        }
    });
    languageButtons.forEach((button) => {
        const isActive = button.dataset.languageChoice === activeLang;
        button.classList.toggle("is-active", isActive);
        button.setAttribute("aria-pressed", String(isActive));
    });
    exampleSearch.placeholder = t("exampleSearchPlaceholder");
    exampleSearch.setAttribute("aria-label", t("exampleSearchAria"));
    updateRunButton();
    if (isRunning) {
        result.textContent = t("running");
        types.textContent = t("running");
    } else if (!latestRun) {
        renderNotRunYet();
    }
}

function setupExampleButtons(): void {
    applyEdit.addEventListener("click", () => {
        const {source, edit} = examples[activeExampleIndex];
        if (!edit || sourceInput.value !== source) return;
        const at = source.indexOf(edit.prefix + edit.from);
        if (at < 0) return;
        const start = at + edit.prefix.length;
        sourceInput.setRangeText(edit.to, start, start + edit.from.length, "select");
        sourceInput.dispatchEvent(new Event("input", {bubbles: true}));
        runSource();
        assist.select({start, end: start + edit.to.length});
    });
    restoreButton.addEventListener("click", () => {
        if (!window.confirm(t("discardEdits"))) return;
        drafts.delete(activeExampleIndex);
        loadExample(activeExampleIndex);
        sourceInput.focus();
    });
    exampleSearch.addEventListener("input", () => {
        exampleSearchQuery = exampleSearch.value.trim().toLocaleLowerCase();
        renderExampleButtons();
    });
    renderExamplePicker();
}

function renderExamplePicker(): void {
    renderExampleCategoryButtons();
    renderExampleButtons();
}

function renderExampleCategoryButtons(): void {
    const filters: readonly CategoryFilter[] = ["all", ...categories];
    const fragment = document.createDocumentFragment();
    filters.forEach((category) => {
        const button = document.createElement("button");
        button.type = "button";
        button.className = "example-category-button";
        button.classList.toggle("is-active", category === activeExampleCategory);
        button.setAttribute(
            "aria-pressed",
            String(category === activeExampleCategory),
        );
        button.textContent =
            category === "all"
                ? t("allExamples")
                : CATEGORY_LABELS[category][activeLang];
        button.addEventListener("click", () => {
            activeExampleCategory = category;
            renderExamplePicker();
        });
        fragment.append(button);
    });
    exampleCategoryButtons.replaceChildren(fragment);
}

function renderExampleButtons(): void {
    const visibleExamples = examples
        .map((example, index) => ({ example, index }))
        .filter(({ example }) => {
            const matchesCategory =
                activeExampleCategory === "all" ||
                example.category === activeExampleCategory;
            const matchesSearch =
                exampleSearchQuery === "" ||
                Object.values(example.label).some((label) =>
                    label.toLocaleLowerCase().includes(exampleSearchQuery),
                );
            return matchesCategory && matchesSearch;
        });
    const fragment = document.createDocumentFragment();
    visibleExamples.forEach(({ index }) => {
        const button = document.createElement("button");
        button.type = "button";
        button.className = "example-button";
        button.dataset.exampleIndex = String(index);
        button.addEventListener("click", () => {
            if (index !== activeExampleIndex) loadExample(index);
            else if (!drafts.has(index)) runSource();
            sourceInput.focus();
        });
        fragment.append(button);
    });
    exampleButtons.replaceChildren(fragment);
    updateExampleButtonState();
    exampleEmpty.hidden = visibleExamples.length > 0;
    exampleEmpty.textContent = t("noMatchingExamples");
}

function loadExample(index: number): void {
    activeExampleIndex = index;
    const draft = drafts.get(index);
    sourceInput.value = draft ?? examples[index].source;
    outputTabs.sourceChanged();
    assist.change(true);
    editorSurface.scrollTop = 0;
    editorSurface.scrollLeft = 0;
    keepSourceScrollAtOrigin();
    updateExampleButtonState();
    if (draft === undefined) {
        runSource();
    } else {
        // Returning to unfinished code must not run it, even after a manual Stop.
        invalidateRun();
        outputTabs.showResult();
        renderColor();
    }
}

function updateExampleButtonState(): void {
    const {edit} = examples[activeExampleIndex];
    firstEdit.hidden = !edit || drafts.has(activeExampleIndex);
    if (edit) {
        editPrompt.textContent = edit.prompt[activeLang];
        applyEdit.textContent = activeLang === "ja" ? `${edit.to} で実行` : `Run with ${edit.to}`;
    }
    const title = requireElement<HTMLElement>("#example-title");
    title.textContent = examples[activeExampleIndex].label[activeLang];
    title.classList.toggle("is-edited", drafts.has(activeExampleIndex));
    restoreButton.hidden = !drafts.has(activeExampleIndex);
    exampleButtons.querySelectorAll<HTMLButtonElement>("button").forEach((button) => {
        const index = Number(button.dataset.exampleIndex);
        const example = examples[index];
        if (!example) {
            return;
        }
        const name = example.label[activeLang];
        button.textContent = name;
        button.classList.toggle("is-edited", drafts.has(index));
        if (drafts.has(index)) button.setAttribute("aria-label", name + " (" + t("edited") + ")");
        else button.removeAttribute("aria-label");
        button.classList.toggle("is-active", index === activeExampleIndex);
        button.setAttribute("aria-pressed", String(index === activeExampleIndex));
    });
}

function showRunLoading(): void {
    isRunning = true;
    updateRunButton();
    result.classList.remove("is-error");
    types.classList.remove("is-error");
    result.classList.add("is-loading");
    types.classList.add("is-loading");
    result.setAttribute("aria-busy", "true");
    types.setAttribute("aria-busy", "true");
    result.textContent = t("running");
    types.textContent = t("running");
}

function renderNotRunYet(): void {
    result.classList.remove("is-error", "is-loading");
    types.classList.remove("is-error", "is-loading");
    result.removeAttribute("aria-busy");
    types.removeAttribute("aria-busy");
    result.textContent = t("notRunYet");
    types.textContent = t("notRunYet");
}

function updateRunButton(): void {
    runButton.textContent = isRunning ? t("stop") : t("run");
    runButton.classList.toggle("is-loading", isRunning);
    runButton.setAttribute("aria-busy", String(isRunning));
}

function scheduleRenderColor(): void {
    if (pendingRenderColor !== 0) {
        return;
    }
    pendingRenderColor = window.requestAnimationFrame(() => {
        pendingRenderColor = 0;
        renderColor();
    });
}

function renderColor(): void {
    assist.render();
    syncEditorLayout();
}

function syncEditorLayout(): void {
    sourceInput.style.width = "100%";
    sourceInput.style.height = "auto";
    editorHighlight.style.width = "100%";
    editorHighlight.style.minHeight = "100%";

    const width = Math.max(
        editorSurface.clientWidth,
        sourceInput.scrollWidth,
        editorHighlight.scrollWidth,
    );
    sourceInput.style.width = `${width}px`;
    editorHighlight.style.width = `${width}px`;

    const height = Math.max(
        editorSurface.clientHeight,
        sourceInput.scrollHeight,
        editorHighlight.scrollHeight,
    );
    sourceInput.style.height = `${height}px`;
    editorHighlight.style.minHeight = `${height}px`;
    keepSourceScrollAtOrigin();
}

function keepSourceScrollAtOrigin(): void {
    sourceInput.scrollTop = 0;
    sourceInput.scrollLeft = 0;
}

function resolveInitialLang(): Lang {
    const stored = preference("lang");
    if (stored === "ja" || stored === "en") {
        return stored;
    }
    return navigator.language.toLowerCase().startsWith("ja") ? "ja" : "en";
}

function t(key: MessageKey): string {
    return messages[activeLang][key] ?? messages.en[key];
}

function isMessageKey(key: string | undefined): key is MessageKey {
    return key !== undefined && key in messages.en;
}

function requireElement<T extends Element>(selector: string): T {
    const element = document.querySelector<T>(selector);
    if (!element) {
        throw new Error(`playground DOM is incomplete: ${selector}`);
    }
    return element;
}
