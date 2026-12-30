/** A piece of the source: `source.slice(start, end)`. */
export interface Span {
  start: number;
  end: number;
}

/** What to verify: a source, and whether it may be written in liquid-fixpoint's Horn syntax too. */
export interface Task {
  source: string;
  compat: boolean;
}

/** A head that doesn't hold. */
export interface Failure {
  tag?: string;
  /** Where its predicate is written. */
  span: Span;
}

/** How a verification ended. */
export type Report =
  | { kind: "safe"; ms: number }
  | { kind: "unsafe"; ms: number; failures: Failure[] }
  /** The source is wrong, or the solver failed. */
  | { kind: "error"; message: string; span?: Span }
  /** The solver stopped working, for example because the stack overflowed. */
  | { kind: "crash"; message: string }
  /** The solver couldn't be loaded. */
  | { kind: "not-loaded"; message: string }
  | { kind: "killed" };

/** Runs one verification at a time in a worker, which is loaded in advance and replaced when it is killed. */
export class Verifier {
  /** It is `null` after it failed to load, until the next verification tries again. */
  #worker: Worker | null = null;
  /** Reports the end of the current verification. It is `null` if there is none. */
  #report: ((report: Report) => void) | null = null;

  constructor() {
    this.#start();
  }

  /** Verifies `task`. No other verification may be running. */
  verify(task: Task): Promise<Report> {
    return new Promise((resolve) => {
      this.#report = resolve;
      const worker = this.#worker ?? this.#start();
      worker.postMessage(task);
    });
  }

  /** Ends the current verification, if there is one, with the report `killed`. */
  kill() {
    if (!this.#report) return;
    this.#stop();
    this.#start();
    this.#end({ kind: "killed" });
  }

  #start(): Worker {
    const worker = new Worker(new URL("./worker.ts", import.meta.url), { type: "module" });
    this.#worker = worker;
    worker.onmessage = ({ data: report }: MessageEvent<Report>) => {
      // A message may still arrive from a worker that was stopped.
      if (worker !== this.#worker) return;
      if (report.kind === "not-loaded") this.#stop();
      if (report.kind === "crash") {
        // The instance is in an unknown state.
        this.#stop();
        this.#start();
      }
      this.#end(report);
    };
    worker.onerror = (event) => {
      if (worker !== this.#worker) return;
      this.#stop();
      this.#end({ kind: "not-loaded", message: event.message || "The worker didn't start." });
    };
    return worker;
  }

  #stop() {
    this.#worker?.terminate();
    this.#worker = null;
  }

  #end(report: Report) {
    this.#report?.(report);
    this.#report = null;
  }
}
