import {listing, change} from "./library.js";
import {$, button, editorURL, el, icon, lang, notice, t} from "./ui.js";
import {create, editFolder, removeFolder, download, importFiles, move, erase, options} from "./actions.js";

const views = {all: t("プロジェクト", "Projects"), star: t("お気に入り", "Favorites"), trash: t("ゴミ箱", "Trash")};
const selected = new Set();
let projects = [], folders = [], visible = [], view = "all", current = "", sort = "date", direction = -1;
const date = new Intl.DateTimeFormat(lang, {year: "numeric", month: "short", day: "numeric", hour: "2-digit", minute: "2-digit"});

function menu(open) {
    $("menu").setAttribute("aria-expanded", String(open));
    $("sidebar").classList.toggle("expanded", open);
    $("shade").hidden = !open;
}
$("menu").onclick = () => menu($("shade").hidden);
$("shade").onclick = () => menu(false);
addEventListener("keydown", e => {
    if (e.key === "Escape" && !$("modal").open) menu(false);
});

function matches(project, page, name) {
    if (page === "trash") return project.trashed;
    if (project.trashed) return false;
    if (page === "star") return project.starred;
    if (page === "folder") return project.folder === name;
    return true;
}

function show(page, name = "") {
    menu(false);
    view = page;
    current = name;
    $("search").value = "";
    selected.clear();
    notice("");
    render();
}

function folderView(name) {
    show(name ? "folder" : "all", name);
}

async function refresh(folder) {
    try {
        [projects, folders] = await listing();
        if (folder !== undefined) return folderView(folder);
        if (current && !folders.includes(current)) return show("all");
        render();
    } catch {
        notice(t("このブラウザの保存領域を開けません。設定を確認してください。",
            "Storage is unavailable in this browser. Check your settings."), true);
    }
}

function nav(page, name) {
    const label = name ?? (page === "all" ? t("すべて", "All projects") : views[page]);
    const item = button(label, page, () => show(page, name));
    item.title = label;
    if (view === page && (page !== "folder" || current === name)) item.setAttribute("aria-current", "page");
    item.append(el("small", projects.filter(project => matches(project, page, name)).length));
    return item;
}

function modify(ids, patch) {
    change(ids, patch).then(() => refresh()).catch(() => {
        notice(t("変更を保存できません。一覧を更新してください。", "Could not save. Refresh the list and try again."), true);
    });
}

function row(project) {
    const {id, name, starred, trashed} = project;
    const line = el("div", undefined, "row");
    const check = el("input");
    check.type = "checkbox";
    check.value = id;
    check.ariaLabel = t(name + " を選択", "Select " + name);
    check.checked = selected.has(id);
    check.onchange = () => {
        if (check.checked) selected.add(id);
        else selected.delete(id);
        updateTools();
    };
    const title = el(trashed ? "span" : "a", undefined, "project");
    if (!trashed) title.href = editorURL(id);
    const info = el("span");
    info.append(el("b", name), el("small", project.count + t(" ファイル", " files") + "  ·  " + (project.lang === "ja" ? "日本語" : "English")));
    title.append(icon("file"), info);
    title.title = name;
    const folder = el("span", project.folder || "—", "folder");
    folder.title = project.folder;
    line.append(check, title, folder, el("span", date.format(project.updated), "date"));
    if (trashed) {
        line.append(button(t("元に戻す", "Restore"), "restore", () => modify([id], {trashed: false}), "icon"),
            button(t("完全に削除", "Delete permanently"), "trash", () => erase([id], true, refresh), "icon"));
    } else {
        const star = button(t("お気に入り", "Favorite"), "star", () => modify([id], {starred: !starred}), "icon");
        star.setAttribute("aria-pressed", String(Boolean(starred)));
        line.append(star, button(t("その他の操作", "More actions"), "more", () => options(project, folders, refresh), "icon"));
    }
    return line;
}

function updateTools() {
    const all = $("all");
    all.disabled = visible.length === 0;
    all.checked = selected.size > 0 && selected.size === visible.length;
    all.indeterminate = selected.size > 0 && !all.checked;
    const ids = visible.filter(p => !selected.size || selected.has(p.id)).map(p => p.id);
    $("clear").hidden = !selected.size;
    $("count").textContent = selected.size || visible.length;
    $("list-heading").textContent = selected.size ? t("選択中", "Selected") : t("原稿一覧", "Documents");
    const tools = $("tools");
    tools.replaceChildren();
    if (selected.size) {
        const trash = view === "trash";
        tools.append(
            trash ? button(t("元に戻す", "Restore"), "restore", () => modify(ids, {trashed: false})) :
                button(t("移動", "Move"), "folder", () => move(ids, folders, refresh)),
            button(trash ? t("完全に削除", "Delete permanently") : t("ゴミ箱へ", "Trash"), "trash",
                () => erase(ids, trash, refresh)),
        );
    }
    if (view !== "trash" && ids.length) {
        tools.append(button(t("一括ダウンロード", "Download ZIP"), "download", () => download(ids), selected.size ? "primary" : "bordered"));
    }
}

function render() {
    $("heading").textContent = current || views[view];
    $("edit-folder").hidden = $("remove-folder").hidden = !current;
    $("views").replaceChildren(...Object.keys(views).map(key => nav(key)));
    $("folders").replaceChildren(...folders.map(name => nav("folder", name)));
    if (!folders.length) $("folders").append(el("small", t("フォルダはまだありません。", "Your folders will appear here.")));
    const term = $("search").value.toLowerCase().trim();
    $("templates").hidden = Boolean(term) || view === "trash" || view === "star";
    visible = projects.filter(project => matches(project, view, current) && project.name.toLowerCase().includes(term));
    visible.sort((a, b) => direction * (sort === "date" ? a.updated - b.updated : a.name.localeCompare(b.name, lang)));
    for (const key of ["date", "name"]) {
        $("by-" + key).dataset.sort = sort !== key ? "" : direction > 0 ? "↑" : "↓";
    }
    const shown = new Set(visible.map(p => p.id));
    for (const id of selected) if (!shown.has(id)) selected.delete(id);
    $("rows").replaceChildren(...visible.map(row));
    updateTools();
    $("empty").hidden = visible.length > 0;
    const [title, hint] = term ? [t("該当する原稿がありません", "No matches"), t("別の名前で検索してください。", "Try another name.")]
        : view === "star" ? [t("お気に入りはありません", "No favorites"), t("原稿の星を押して追加できます。", "Use the star next to a project to add it.")]
        : view === "trash" ? [t("ゴミ箱は空です", "Trash is empty"), ""]
        : [t("まだ原稿がありません", "No projects yet"), t("テンプレートを選ぶか、Yumark の原稿や ZIP を取り込んでください。", "Choose a template or import a Yumark manuscript or ZIP.")];
    $("empty").querySelector("strong").textContent = title;
    $("empty").querySelector("p").textContent = hint;
}

$("new").onclick = () => { menu(false); create(folders, current); };
for (const tile of document.querySelectorAll("[data-start]")) tile.onclick = () => create(folders, current, tile.dataset.start);
$("import").onclick = () => { menu(false); $("file").click(); };
$("file").onchange = event => {
    const files = [...event.target.files];
    event.target.value = "";
    if (files.length) importFiles(files, current, async n => {
        await refresh("");
        notice(t(n + " 件のプロジェクトを追加しました。", n + " project(s) imported."));
    });
};
$("new-folder").onclick = () => { menu(false); editFolder("", refresh); };
$("edit-folder").onclick = () => editFolder(current, refresh);
$("remove-folder").onclick = () => removeFolder(current, refresh);
$("all").onchange = () => {
    selected.clear();
    if ($("all").checked) for (const p of visible) selected.add(p.id);
    render();
};
$("clear").onclick = () => { selected.clear(); render(); };
$("search").oninput = () => { selected.clear(); render(); };
for (const key of ["date", "name"]) {
    $("by-" + key).onclick = () => {
        direction = key === sort ? -direction : key === "name" ? 1 : -1;
        sort = key;
        render();
    };
}

addEventListener("pageshow", () => refresh());
addEventListener("focus", () => refresh());
