import { defineConfig } from "vite";

export default defineConfig({
    base: "./",
    build: { target: "es2022" },
    worker: { format: "es" },
    server: { fs: { allow: [".", "../../examples/playground"] } },
});
