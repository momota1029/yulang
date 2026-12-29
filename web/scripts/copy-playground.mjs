// Start web/dist from the built playground. The docs build then merges its
// pages into the same directory (docs/scripts/externalize-inline-scripts.mjs).
import { cp, rm, stat } from "node:fs/promises";

const playgroundDist = new URL("../playground/dist/", import.meta.url);
const webOutDir = new URL("../dist/", import.meta.url);

await stat(new URL("index.html", playgroundDist));
await rm(webOutDir, { recursive: true, force: true });
await cp(playgroundDist, webOutDir, { recursive: true });

// The README links to the typeset papers, including their five sunlight choices.
await cp(new URL("../sunlight/", import.meta.url), new URL("sunlight/", webOutDir), { recursive: true });
