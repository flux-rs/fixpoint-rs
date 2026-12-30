import type { Span, Task } from "./verifier";

export type { Span };

/** Something wrong in the source. */
export interface Diagnostic {
  message: string;
  span: Span;
}

/** A use of a declared name. */
export interface Use {
  span: Span;
  /** The sort the name is at here, if its sort is polymorphic. */
  sort?: string;
}

/** A declaration: of a sort, sort parameter, global, local variable, kvar or qualifier. */
export interface Decl {
  /** Where its name is declared. It is `undefined` for a built-in. */
  span?: Span;
  /** What it is, such as `x : Int`. */
  info: string;
  uses: Use[];
}

/** What the analysis of a source finds: what is wrong, and the declarations with the uses of their names. */
export interface Analysis {
  errors: Diagnostic[];
  decls: Decl[];
}

/** A request to the worker. */
export interface Request {
  id: number;
  task: Task;
}

/** The worker's answer to the request `id`. The analysis is `null` if the analyzer couldn't be loaded. */
export interface Response {
  id: number;
  analysis: Analysis | null;
}

/**
 * Analyzes tasks in a worker, in the order they are asked for. Each request is timed, from when it is sent to when its
 * answer arrives, as a User Timing measure named `analyze <id>`, which profilers show.
 */
export class Analyzer {
  #worker = new Worker(new URL("./analyzerWorker.ts", import.meta.url), { type: "module" });
  #next = 0;
  /** Gets the answer to each request still running, by its id. */
  #pending = new Map<number, (analysis: Analysis | null) => void>();

  constructor() {
    this.#worker.onmessage = ({ data: { id, analysis } }: MessageEvent<Response>) => {
      this.#pending.get(id)?.(analysis);
      this.#pending.delete(id);
      performance.measure(`analyze ${id}`, mark(id));
      performance.clearMarks(mark(id));
    };
    this.#worker.onerror = () => {
      // The page works without analysis.
      for (const [id, answer] of this.#pending) {
        answer(null);
        performance.clearMarks(mark(id));
      }
      this.#pending.clear();
    };
  }

  /** Analyzes `task`. It is `null` if the analyzer couldn't be loaded. */
  analyze(task: Task): Promise<Analysis | null> {
    return new Promise((resolve) => {
      const id = this.#next++;
      this.#pending.set(id, resolve);
      performance.mark(mark(id));
      const request: Request = { id, task };
      this.#worker.postMessage(request);
    });
  }
}

/** The name of the mark of when the request `id` was sent. */
function mark(id: number): string {
  return `analyze-${id}`;
}
