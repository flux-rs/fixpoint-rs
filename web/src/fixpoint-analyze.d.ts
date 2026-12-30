/**
 * The bindings that check tasks without solving them: the binary `fixpoint-analyze` of the crate `fixpoint-wasm`. Its
 * docs describe them.
 */
declare module "fixpoint-analyze" {
  export interface Span {
    readonly start: number;
    readonly end: number;
  }

  export interface Diagnostic {
    readonly message: string;
    readonly span: Span;
  }

  export interface Use {
    readonly span: Span;
    readonly sort?: string;
  }

  export interface Decl {
    readonly span?: Span;
    readonly info: string;
    readonly uses: Use[];
  }

  export interface Analysis {
    readonly errors: Diagnostic[];
    readonly decls: Decl[];
  }

  export interface Fixpoint {
    /**
     * Parses and elaborates `source`, without solving it, and returns what is wrong in it and its declarations. With
     * `compat`, `source` may be written in liquid-fixpoint's Horn syntax too.
     */
    analyze(source: string, compat: boolean): Analysis;
  }

  export default function create(options?: { printErr?: (line: string) => void }): Promise<Fixpoint>;
}
