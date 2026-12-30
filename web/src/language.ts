import { HighlightStyle, StreamLanguage, syntaxHighlighting, type StringStream } from "@codemirror/language";
import { tags } from "@lezer/highlight";

/** The words that start an item or a tagged head. Elsewhere, they are names. */
const FORMS = new Set(
  `axiom constraint cut declare-const declare-datatype declare-ord-sort declare-sort define-fun distinct qualif
   set-option tag var`.split(/\s+/),
);

/** The words that are never names. */
const KEYWORDS = new Set("and as exists false forall func if lam let mod not or par true".split(" "));

const SORTS = new Set("Array Bag BitVec Bool Int Real Set String bool int real".split(" "));

interface State {
  /** Whether it is inside a string, which may span lines. */
  string: boolean;
  /** Whether the last token was `(`. */
  open: boolean;
}

function token(stream: StringStream, state: State): string | null {
  if (state.string) {
    // Up to the closing quote, or to the end of the line. A backslash escapes the character after it.
    stream.match(/^(?:[^"\\]|\\.?)*/);
    if (stream.eat('"')) state.string = false;
    return null;
  }
  if (stream.eatSpace()) return null;
  if (stream.eat(";")) {
    stream.skipToEnd();
    return "comment";
  }
  const { open } = state;
  state.open = false;
  if (stream.eat('"')) {
    state.string = true;
    return null;
  }
  const atom = stream.match(/^[A-Za-z0-9~!@$%^&*_\-+=<>.?/#':]+/) as RegExpMatchArray | null;
  if (!atom) {
    state.open = stream.next() === "(";
    return null;
  }
  const word = atom[0];
  if (word.startsWith("$")) return "variableName.special";
  if (word.startsWith(":") || KEYWORDS.has(word) || (open && FORMS.has(word))) return "keyword";
  return SORTS.has(word) ? "typeName" : null;
}

const smt2 = StreamLanguage.define<State>({
  name: "smt2",
  startState: () => ({ string: false, open: false }),
  token,
  languageData: { commentTokens: { line: ";" }, closeBrackets: { brackets: ["("] } },
});

const style = HighlightStyle.define([
  { tag: tags.keyword, color: "var(--keyword)" },
  { tag: tags.comment, color: "var(--comment)", fontStyle: "italic" },
  { tag: tags.special(tags.variableName), color: "var(--kvar)" },
  { tag: tags.typeName, color: "var(--sort)" },
]);

/** Highlights keywords, comments, kvars and built-in sorts. */
export const language = [smt2, syntaxHighlighting(style)];
