// Serve the installers from the site root, e.g. https://yulang.momota.pw/install.sh
import { copyFile, mkdir } from "node:fs/promises";

const repoRoot = new URL("../../", import.meta.url);
const webOutDir = new URL("../dist/", import.meta.url);

await mkdir(webOutDir, { recursive: true });
await Promise.all(
  ["install.sh", "install.ps1", "uninstall.sh", "uninstall.ps1"].map((name) =>
    copyFile(new URL(`scripts/${name}`, repoRoot), new URL(name, webOutDir)),
  ),
);
