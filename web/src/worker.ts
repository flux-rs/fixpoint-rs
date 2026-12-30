/** Solves tasks off the main thread, which `solve` would block. Gets tasks, and answers each with a `Report`. */

import create, { type Span as WasmSpan } from "fixpoint-verify";
import type { Report, Span, Task } from "./verifier";

const fixpoint = create();
// A failure is reported by `verify`. This only keeps it from being an unhandled rejection until then.
fixpoint.catch(() => {});

self.onmessage = async (event: MessageEvent<Task>) => {
  self.postMessage(await verify(event.data));
};

async function verify({ source, compat }: Task): Promise<Report> {
  let instance;
  try {
    instance = await fixpoint;
  } catch (error) {
    return { kind: "not-loaded", message: String(error) };
  }

  const start = performance.now();
  try {
    const { safe, failed } = instance.solve(source, compat);
    const ms = performance.now() - start;
    if (safe) return { kind: "safe", ms };
    const failures = failed.map(({ tag, span }) => ({ tag, span: copy(span) }));
    return { kind: "unsafe", ms, failures };
  } catch (error) {
    if (error instanceof instance.SolveError) {
      return { kind: "error", message: error.message, span: error.span && copy(error.span) };
    }
    return { kind: "crash", message: String(error) };
  }
}

/** Copies a span out of the memory of the wasm instance, since only plain objects can be sent. */
function copy({ start, end }: WasmSpan): Span {
  return { start, end };
}
