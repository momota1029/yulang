// Keep the optional Latin Modern text faces in Preview.add_roman argument order.
import {spawnSync} from "node:child_process";
import {copyFileSync, existsSync, mkdirSync, rmSync, writeFileSync} from "node:fs";
import {join, resolve} from "node:path";
import {fileURLToPath} from "node:url";

export const romanFaces = [
    "lmroman10-regular", "lmroman10-bold", "lmroman8-regular", "lmromancaps10-regular", "lmroman7-regular",
];

export const scriptFace = "STIXTwoMath-Regular";
export const scriptLicense = "STIXTwoMath-OFL.txt";

function findFont(face) {
    const name = face + ".otf";
    const dir = process.env.YUMARK_FONTS;
    if (dir) return existsSync(join(dir, name)) ? join(dir, name) : null;
    const result = spawnSync("kpsewhich", [name], {encoding: "utf8"});
    return result.status === 0 ? result.stdout.trim() : null;
}

export function stageFonts(dest) {
    mkdirSync(dest, {recursive: true});
    for (const face of ["latinmodern-math", "HaranoAjiMincho-Regular", "HaranoAjiGothic-Medium"]) {
        const path = findFont(face);
        if (!path) throw Error("Missing " + face + ".otf");
        copyFileSync(path, join(dest, face + ".otf"));
    }
    // The Playground staging directory can be reused after switching font sources.
    const paths = romanFaces.map(findFont);
    const complete = paths.every(Boolean);
    for (const [i, face] of romanFaces.entries()) {
        const output = join(dest, face + ".otf");
        if (complete) copyFileSync(paths[i], output);
        else if (!paths[i] || resolve(paths[i]) !== resolve(output)) rmSync(output, {force: true});
    }
    const script = findFont(scriptFace);
    const output = join(dest, scriptFace + ".otf");
    if (script) {
        copyFileSync(new URL("../fonts/" + scriptLicense, import.meta.url), join(dest, scriptLicense));
        copyFileSync(script, output);
    } else {
        rmSync(output, {force: true});
        rmSync(join(dest, scriptLicense), {force: true});
    }
    for (const family of ["LatinModernMath", "HaranoAji", "LatinModern"]) {
        const name = family + "-LICENSE.txt";
        copyFileSync(new URL("../fonts/" + name, import.meta.url), join(dest, name));
    }
    return complete ? romanFaces : [];
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
    const dest = process.argv[2];
    const faces = stageFonts(dest);
    const script = existsSync(join(dest, scriptFace + ".otf")) ? scriptFace : null;
    writeFileSync(join(dest, "roman-fonts.js"),
        "export default " + JSON.stringify(faces) + ";\nexport const script = " + JSON.stringify(script) + ";\n");
}
