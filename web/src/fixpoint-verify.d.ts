/** The bindings that solve tasks: the binary `fixpoint-verify` of the crate `fixpoint-wasm`. Its docs describe them. */
declare module "fixpoint-verify" {
  export interface Span {
    readonly start: number;
    readonly end: number;
  }

  export interface Failure {
    readonly tag?: string;
    readonly span: Span;
  }

  export interface Outcome {
    readonly safe: boolean;
    readonly failed: Failure[];
  }

  export interface SolveError {
    readonly message: string;
    readonly span?: Span;
  }

  export interface Fixpoint {
    /**
     * Blocks until `source` is solved. With `compat`, `source` may be written in liquid-fixpoint's Horn syntax too.
     * Throws a `SolveError` if the source is wrong or the solver fails.
     */
    solve(source: string, compat: boolean): Outcome;
    SolveError: abstract new () => SolveError;
  }

  export default function create(options?: { printErr?: (line: string) => void }): Promise<Fixpoint>;
}
