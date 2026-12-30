# fixpoint-rs

A solver for Horn constraints over SMT expressions, with kvars solved by elimination or by predicate abstraction.

## Crates

| Crate | Contents |
|---|---|
| `fixpoint-core` | The solver, generic over the expression language (`Lang`). |
| `fixpoint-lang` | The built-in `.smt2` constraint language: syntax, sort checking, and encoding into SMT. |
| `fixpoint-smt` | SMT terms, printing, and the solver backends: z3 and cvc5, as processes or through their APIs. |
| `fixpoint-cli` | The `fixpoint` command-line tool. |
| `fixpoint-wasm` | JavaScript bindings, compiled to wasm with Emscripten. |
| `fixpoint-data-structures` | Typed indices, index vectors, bit sets and slice pools. |
| `fixpoint-profile` | Timers for the phases of a solve. |

The syntax of the constraint language is documented in the `syntax` module of `fixpoint-lang`.

## Building and testing

`fixpoint` runs z3 or cvc5 as a process by default, so either needs to be on `PATH`. To also build the bindings to
their libraries, use `cargo x`, which downloads them into `external/`:

```sh
cargo x build
cargo x test
cargo x run tests/horn/pos/mod00.smt2 -- --api
```

Plain `cargo build` and `cargo test` build without the bindings. The tests run both z3 and cvc5, so both must be on
`PATH`.

## Web page

`web` is a page that solves tasks in the browser, with the solver compiled to wasm. Building it needs cmake, ninja, npm
and Emscripten's `emcmake` on `PATH`:

```sh
cargo x build-web
python3 -m http.server -d target/web
```

To work on the page, run `npm run dev` in `web` once the bindings are built, by `cargo x build-web` or
`cargo x build-wasm`.

## Other directories

- `tests/horn`: the regression tests, each with its expected outcome.
- `tests/corpus`: scripts that generate larger queries from flux and liquid-haskell, and compare fixpoint-rs with
  liquid-fixpoint on them.
- `experiments`: measurements behind some design choices.
