/** Analyzes tasks off the main thread. Gets requests, and answers each with its id and an `Analysis`. */

import create, { type Analysis as WasmAnalysis, type Span as WasmSpan } from "fixpoint-analyze";
import type { Analysis, Request, Response, Span } from "./analyzer";

const fixpoint = create();

self.onmessage = async ({ data: { id, task } }: MessageEvent<Request>) => {
  let analysis: Analysis | null = null;
  try {
    const instance = await fixpoint;
    analysis = copy(instance.analyze(task.source, task.compat));
  } catch {
    // The page works without analysis: it just shows nothing.
  }
  const response: Response = { id, analysis };
  self.postMessage(response);
};

/** Copies `analysis` out of the memory of the wasm instance, since only plain objects can be sent. */
function copy({ errors, decls }: WasmAnalysis): Analysis {
  return {
    errors: errors.map(({ message, span }) => ({ message, span: copySpan(span) })),
    decls: decls.map(({ span, info, uses }) => ({
      span: span && copySpan(span),
      info,
      uses: uses.map(({ span, sort }) => ({ span: copySpan(span), sort })),
    })),
  };
}

function copySpan({ start, end }: WasmSpan): Span {
  return { start, end };
}
