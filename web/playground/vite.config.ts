import { resolve } from "node:path";
import { defineConfig } from "vite";

export default defineConfig({
    base: "./",
    publicDir: resolve(import.meta.dirname, "../..", process.env.CARGO_TARGET_DIR || "target", "playground-static"),
    build: { target: "es2022" },
    worker: { format: "es" },
    server: { fs: { allow: [".", "../../examples/playground"] } },
});
