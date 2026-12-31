import { resolve } from "node:path";
import tailwindcss from "@tailwindcss/vite";
import react from "@vitejs/plugin-react";
import { defineConfig } from "vite";

const root = resolve(import.meta.dirname, "..");
const target = resolve(root, process.env.CARGO_TARGET_DIR ?? "target");

export default defineConfig({
  // Relative links work at any path, such as that of a GitHub Pages site.
  base: "./",
  plugins: [react(), tailwindcss()],
  resolve: {
    alias: {
      // What `cargo x build-wasm` writes. Each loads the wasm next to it.
      "fixpoint-verify": resolve(target, "wasm32-unknown-emscripten/release/fixpoint-verify.js"),
      "fixpoint-analyze": resolve(target, "wasm32-unknown-emscripten/release/fixpoint-analyze.js"),
    },
  },
  worker: { format: "es" },
  // The bindings and the examples are outside this directory.
  server: { fs: { allow: [root, target] } },
  build: {
    outDir: resolve(target, "web"),
    emptyOutDir: true,
    rolldownOptions: {
      // The bindings can also run in Node, where they import `node:module`. That code never runs in the page, so
      // Vite's warning that the module is left out of it isn't worth showing.
      onLog(level, log, handler) {
        if (log.plugin === "rolldown:vite-resolve" && log.message.includes('Module "node:module" has been externalized')) {
          return;
        }
        handler(level, log);
      },
    },
  },
});
