// Listing projects should not read the text of every manuscript. Metadata
// and contents commit together, including when importing an entire ZIP.
let connection;
function connect() {
    return connection ??= new Promise((resolve, reject) => {
        const request = indexedDB.open("yumark:projects", 1);
        request.onupgradeneeded = () => {
            const db = request.result;
            db.createObjectStore("projects", {keyPath: "id"});
            db.createObjectStore("books");
            db.createObjectStore("folders");
        };
        request.onsuccess = () => resolve(request.result);
        request.onerror = () => reject(request.error);
    });
}

function read(request) {
    return new Promise((resolve, reject) => {
        request.onsuccess = () => resolve(request.result);
        request.onerror = () => reject(request.error);
    });
}

async function transaction(mode, action) {
    const db = await connect();
    const tx = db.transaction(["projects", "books", "folders"], mode);
    const done = new Promise((resolve, reject) => {
        tx.oncomplete = resolve;
        tx.onabort = () => reject(tx.error);
    });
    try {
        const result = await action(tx.objectStore("projects"), tx.objectStore("books"), tx.objectStore("folders"));
        await done;
        return result;
    } catch (error) {
        try { tx.abort(); } catch {} // The failed request may already have aborted it.
        await done.catch(() => {});
        throw error;
    }
}

export const listing = () => transaction("readonly", (projects, _, folders) =>
    Promise.all([read(projects.getAll()), read(folders.getAllKeys())]));

function check(meta) {
    if (!meta || meta.trashed) throw new Error("unavailable");
    return meta;
}

// Read a consistent snapshot before starting an asynchronous batch export.
export const load = ids => transaction("readonly", (projects, books) =>
    Promise.all(ids.map(async id => {
        const [meta, book] = await Promise.all([read(projects.get(id)), read(books.get(id))]);
        return {...check(meta), ...book};
    })));

export function add(entries) {
    return transaction("readwrite", (projects, books, folders) =>
        entries.map(({name, folder = "", lang, files, active}) => {
            const id = Array.from(crypto.getRandomValues(new Uint8Array(16)), n => n.toString(16).padStart(2, "0")).join("");
            if (folder) folders.put(true, folder);
            projects.add({id, name, folder, lang, updated: Date.now(), rev: 0, count: Object.keys(files).length});
            books.add({files, active}, id);
            return id;
        }));
}

export function save(id, revision, book) {
    return transaction("readwrite", async (projects, books) => {
        const meta = check(await read(projects.get(id)));
        if (meta.rev !== revision) throw new Error("conflict");
        books.put(book, id);
        projects.put({...meta, rev: revision + 1, updated: Date.now(), count: Object.keys(book.files).length});
    });
}

export function change(ids, patch) {
    return transaction("readwrite", async (projects, books, folders) => {
        if (patch.folder) folders.put(true, patch.folder);
        const restoring = patch.trashed === false;
        for (const id of ids) {
            const meta = await read(projects.get(id));
            if (!meta || Boolean(meta.trashed) !== restoring) throw new Error("unavailable");
            projects.put({...meta, ...patch});
        }
    });
}

export function discard(ids) {
    return transaction("readwrite", async (projects, books) => {
        for (const id of ids) {
            if (!(await read(projects.get(id)))?.trashed) throw new Error("unavailable");
            projects.delete(id);
            books.delete(id);
        }
    });
}

// Removing a folder only ungroups its members, including items in the trash.
export function folder(name, previous) {
    return transaction("readwrite", async (projects, _, folders) => {
        if (name) folders.add(true, name);
        if (!previous) return;
        folders.delete(previous);
        for (const project of await read(projects.getAll())) {
            if (project.folder === previous) projects.put({...project, folder: name});
        }
    });
}
