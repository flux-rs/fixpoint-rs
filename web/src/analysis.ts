import { Compartment, type EditorState, type Extension, RangeSetBuilder, StateEffect, StateField } from "@codemirror/state";
import {
  Decoration,
  type DecorationSet,
  EditorView,
  hoverTooltip,
  keymap,
  showTooltip,
  type Tooltip,
  ViewPlugin,
  type ViewUpdate,
} from "@codemirror/view";
import { Vim } from "@replit/codemirror-vim";
import type { Analysis, Decl, Diagnostic } from "./analyzer";
import { appendHighlighted } from "./language";
import { Message } from "./marks";

/** How long after the last change the text is analyzed, in milliseconds. */
const DELAY = 200;

/** Analyzes a source. It is `null` if the analyzer couldn't be loaded. */
export type Analyze = (source: string) => Promise<Analysis | null>;

/**
 * Analyzes the text as it is written, with `analyze`: underlines what is wrong, and with `errorLens` tints its line and
 * shows the message after it, highlights the declaration and the uses of the name at the cursor, shows what is wrong and
 * what a name is on hover, and jumps to the declaration of the name at the cursor with F12 (or `gd` in vim mode), of
 * the one clicked with Ctrl or ⌘, or of the one right-clicked, from its menu.
 */
export function analysis(analyze: Analyze, errorLens: boolean) {
  return [
    names,
    errors,
    errorLensMode.of(errorLensExtension(errorLens)),
    ViewPlugin.define((view) => new Runner(view, analyze)),
    highlights,
    tooltips,
    keymap.of([{ key: "F12", run: (view) => goToDecl(view, view.state.selection.main.head) }]),
    EditorView.domEventHandlers({ mousedown: goToClicked, contextmenu: openMenu }),
    menu,
    theme,
  ];
}

/** Shows the errors as Error Lens does, or only underlined. */
export function setErrorLens(view: EditorView, enabled: boolean) {
  view.dispatch({ effects: errorLensMode.reconfigure(errorLensExtension(enabled)) });
}

/** Analyzes the text again, as when an option of the analysis changes. */
export function reanalyze(view: EditorView) {
  view.dispatch({ effects: reanalyzeEffect.of(null) });
}

/** What the analysis of the current text finds wrong: nothing if there is no analysis of it yet. */
export function analysisErrors(state: EditorState): Diagnostic[] {
  return state.field(names, false)?.errors ?? [];
}

/** An occurrence of a name: where its declaration is written, or a use. */
interface Occurrence {
  from: number;
  to: number;
  /** The index of its declaration. */
  decl: number;
  /** Whether it is the declaration itself. */
  declared: boolean;
  /** The sort the name is at here, if its sort is polymorphic. */
  sort?: string;
}

/** The analysis of the current text, with the occurrences of the names sorted by where they start. */
interface Value {
  errors: Diagnostic[];
  decls: Decl[];
  occurrences: Occurrence[];
}

const setAnalysis = StateEffect.define<Analysis>();
const reanalyzeEffect = StateEffect.define<null>();

/** The analysis of the current text. It is `null` until there is one, and once the text changes. */
const names = StateField.define<Value | null>({
  create: () => null,
  update(value, tr) {
    for (const effect of tr.effects) {
      if (effect.is(setAnalysis)) return build(effect.value);
    }
    return tr.docChanged ? null : value;
  },
});

function build({ errors, decls }: Analysis): Value {
  const occurrences = decls.flatMap((decl, index): Occurrence[] => {
    const uses = decl.uses.map(({ span, sort }) => ({ from: span.start, to: span.end, decl: index, declared: false, sort }));
    if (!decl.span) return uses;
    return [{ from: decl.span.start, to: decl.span.end, decl: index, declared: true }, ...uses];
  });
  occurrences.sort((a, b) => a.from - b.from);
  return { errors, decls, occurrences };
}

/**
 * The errors of the latest analysis, underlined, each with its message in its spec. They follow the text as it is
 * edited, until the next analysis replaces them.
 */
const errors = StateField.define<DecorationSet>({
  create: () => Decoration.none,
  update(value, tr) {
    for (const effect of tr.effects) {
      if (effect.is(setAnalysis)) return underline(tr.state, effect.value.errors);
    }
    return value.map(tr.changes);
  },
  provide: (field) => EditorView.decorations.from(field),
});

function underline(state: EditorState, errors: Diagnostic[]): DecorationSet {
  const length = state.doc.length;
  const ranges = errors.flatMap(({ message, span }) => {
    // A mark can't be empty: an error between two characters underlines the one after it, or else the one before.
    let { start: from, end: to } = span;
    if (from === to) [from, to] = to < length ? [from, to + 1] : [Math.max(0, from - 1), to];
    if (from === to) return [];
    return [Decoration.mark({ class: "cm-analysisError", message }).range(from, to)];
  });
  return Decoration.set(ranges, true);
}

const errorLensMode = new Compartment();

function errorLensExtension(enabled: boolean): Extension {
  return enabled ? EditorView.decorations.compute([errors], (state) => lens(state)) : [];
}

const errorLine = Decoration.line({ class: "cm-errorLine" });

/**
 * The errors underlined, as Error Lens shows them in VS Code: each with its line tinted and its message after the end
 * of the line. It follows the underlines, so it needs no state of its own.
 */
function lens(state: EditorState): DecorationSet {
  const { doc } = state;
  const lines = new Set<number>();
  // The underlines come in order, so the lines and messages do too.
  const builder = new RangeSetBuilder<Decoration>();
  state.field(errors).between(0, doc.length, (from, _to, { spec }) => {
    const line = doc.lineAt(from);
    if (!lines.has(line.from)) builder.add(line.from, line.from, errorLine);
    lines.add(line.from);
    builder.add(line.to, line.to, Decoration.widget({ widget: new Message(spec.message), side: 1 }));
  });
  return builder.finish();
}

/** A piece of the text under the pointer. */
interface Range {
  from: number;
  to: number;
}

/** Whether the pointer at `pos`, on the side `side` of it, is over `range`. */
function under({ from, to }: Range, pos: number, side: -1 | 1): boolean {
  return side === 1 ? from <= pos && pos < to : from < pos && pos <= to;
}

/** The messages of the errors under the pointer at `pos`, on the side `side` of it, with where each is. */
function errorsAt(state: EditorState, pos: number, side: -1 | 1): (Range & { message: string })[] {
  const found: (Range & { message: string })[] = [];
  state.field(errors).between(pos, pos, (from, to, decoration) => {
    if (under({ from, to }, pos, side)) found.push({ from, to, message: decoration.spec.message });
  });
  return found;
}

/** The occurrence at `pos`, if any: one that contains it or touches it. */
function occurrenceAt(value: Value, pos: number): Occurrence | null {
  const { occurrences } = value;
  // The last occurrence that starts at or before `pos`: occurrences don't overlap.
  let low = 0;
  let high = occurrences.length;
  while (low < high) {
    const mid = (low + high) >> 1;
    if ((occurrences[mid] as Occurrence).from <= pos) low = mid + 1;
    else high = mid;
  }
  const found = occurrences[low - 1];
  return found && pos <= found.to ? found : null;
}

/** Analyzes the text, `DELAY` after it last changed, and puts in the state what the analysis of the current text finds. */
class Runner {
  #timer: number | undefined;
  #destroyed = false;

  constructor(
    readonly view: EditorView,
    readonly analyze: Analyze,
  ) {
    this.#schedule();
  }

  update(update: ViewUpdate) {
    const asked = update.transactions.some((tr) => tr.effects.some((effect) => effect.is(reanalyzeEffect)));
    if (update.docChanged || asked) this.#schedule();
  }

  destroy() {
    this.#destroyed = true;
    clearTimeout(this.#timer);
  }

  #schedule() {
    clearTimeout(this.#timer);
    this.#timer = window.setTimeout(() => this.#run(), DELAY);
  }

  async #run() {
    const { doc } = this.view.state;
    const analysis = await this.analyze(doc.toString());
    // If the text changed meanwhile, the analysis of the new one is coming.
    if (!analysis || this.#destroyed || this.view.state.doc !== doc) return;
    this.view.dispatch({ effects: setAnalysis.of(analysis) });
  }
}

const declaration = Decoration.mark({ class: "cm-declaration" });
const use = Decoration.mark({ class: "cm-use" });

/** Highlights the declaration and the uses of the name at the cursor. */
const highlights = ViewPlugin.fromClass(
  class {
    decorations: DecorationSet;

    constructor(view: EditorView) {
      this.decorations = highlight(view.state);
    }

    update(update: ViewUpdate) {
      if (update.selectionSet || update.startState.field(names) !== update.state.field(names)) {
        this.decorations = highlight(update.state);
      }
    }
  },
  { decorations: (plugin) => plugin.decorations },
);

function highlight(state: EditorState): DecorationSet {
  const value = state.field(names);
  const at = value && occurrenceAt(value, state.selection.main.head);
  if (!value || !at) return Decoration.none;
  const ranges = value.occurrences
    .filter(({ decl }) => decl === at.decl)
    .map(({ from, to, declared }) => (declared ? declaration : use).range(from, to));
  return Decoration.set(ranges, true);
}

/** Shows the errors under the pointer, and what the name under it is. */
const tooltips = hoverTooltip((view, pos, side) => {
  const { state } = view;
  const wrong = errorsAt(state, pos, side);
  const value = state.field(names);
  const found = value && occurrenceAt(value, pos);
  const at = found && under(found, pos, side) ? found : null;
  const ranges: Range[] = at ? [...wrong, at] : wrong;
  if (ranges.length === 0) return null;
  return {
    pos: Math.min(...ranges.map(({ from }) => from)),
    end: Math.max(...ranges.map(({ to }) => to)),
    above: true,
    create: () => ({ dom: hoverContent(state, wrong, value, at) }),
  };
});

/**
 * The contents of a hover: a section with each error, and then one with what the name is. At a use of a name whose
 * sort is polymorphic, that is the instance the use is at, and below it the declaration.
 */
function hoverContent(
  state: EditorState,
  wrong: { message: string }[],
  value: Value | null,
  at: Occurrence | null,
): HTMLElement {
  const dom = document.createElement("div");
  for (const { message } of wrong) {
    const section = element("cm-hoverSection cm-hoverError");
    section.textContent = message;
    dom.append(section);
  }
  const decl = at && value?.decls[at.decl];
  if (decl) {
    const section = element("cm-hoverSection");
    if (at.sort !== undefined) section.append(code(`${state.sliceDoc(at.from, at.to)} : ${at.sort}`));
    section.append(code(decl.info, at.sort !== undefined ? "cm-hoverGeneral" : ""));
    dom.append(section);
  }
  return dom;
}

function element(className: string): HTMLElement {
  const dom = document.createElement("div");
  dom.className = className;
  return dom;
}

/** A line of code, highlighted as the editor highlights it. */
function code(text: string, className = ""): HTMLElement {
  const dom = element(`cm-hoverCode ${className}`);
  appendHighlighted(dom, text);
  return dom;
}

/** Where the declaration of the name at `pos` starts, if it is declared in the text. */
function declAt(state: EditorState, pos: number): number | null {
  const value = state.field(names);
  const at = value && occurrenceAt(value, pos);
  return (at && value.decls[at.decl]?.span?.start) ?? null;
}

/** Moves the cursor to the declaration of the name at `pos`, if it is declared in the text. */
function goToDecl(view: EditorView, pos: number): boolean {
  const start = declAt(view.state, pos);
  if (start === null) return false;
  view.dispatch({ selection: { anchor: start }, effects: EditorView.scrollIntoView(start, { y: "center" }) });
  return true;
}

// In vim mode, `gd` is a motion to the declaration of the name at the cursor, which adds a jump point: Ctrl-o goes back.
// Off a name declared in the text it doesn't move.
Vim.defineMotion("goToDecl", (cm, head) => {
  const start = declAt(cm.cm6.state, cm.indexFromPos(head));
  return start === null ? null : cm.posFromIndex(start);
});
Vim.mapCommand("gd", "motion", "goToDecl", { toJumplist: true }, {});

/** Ctrl-click, or ⌘-click, jumps to the declaration of the name clicked. */
function goToClicked(event: MouseEvent, view: EditorView): boolean {
  if (event.button !== 0 || !(event.ctrlKey || event.metaKey)) return false;
  const pos = view.posAtCoords(event);
  if (pos === null || !goToDecl(view, pos)) return false;
  event.preventDefault();
  return true;
}

const setMenu = StateEffect.define<number | null>();

/** The menu of the name right-clicked, at where it is. It closes when the text or the selection changes. */
const menu = StateField.define<Tooltip | null>({
  create: () => null,
  update(tooltip, tr) {
    for (const effect of tr.effects) {
      if (effect.is(setMenu)) return effect.value === null ? null : menuTooltip(effect.value);
    }
    return tr.docChanged || tr.selection ? null : tooltip;
  },
  provide: (field) => showTooltip.from(field),
});

/**
 * Right-clicking a name declared in the text opens its menu in place of the browser's, which right-clicking anything
 * else still opens.
 */
function openMenu(event: MouseEvent, view: EditorView): boolean {
  const pos = view.posAtCoords(event);
  if (pos === null || declAt(view.state, pos) === null) return false;
  event.preventDefault();
  view.dispatch({ effects: setMenu.of(pos) });
  return true;
}

/** The menu of the name at `pos`: its one item jumps to the declaration. Escape, or focus leaving it, closes it. */
function menuTooltip(pos: number): Tooltip {
  return {
    pos,
    create(view) {
      const close = () => view.dispatch({ effects: setMenu.of(null) });
      const dom = element("cm-contextMenu");
      dom.setAttribute("role", "menu");
      const item = menuItem("Go to Definition", "F12");
      // Clicking it would take the focus, and the focus leaving the menu closes it before the click.
      item.addEventListener("mousedown", (event) => event.preventDefault());
      item.addEventListener("click", () => {
        close();
        goToDecl(view, pos);
        view.focus();
      });
      dom.append(item);
      dom.addEventListener("keydown", (event) => {
        if (event.key !== "Escape") return;
        close();
        view.focus();
      });
      dom.addEventListener("focusout", (event) => {
        if (!dom.contains(event.relatedTarget as Node | null)) close();
      });
      return { dom, mount: () => item.focus() };
    },
  };
}

/** An item of a menu, with its label, and its key binding at the end. */
function menuItem(label: string, key: string): HTMLButtonElement {
  const item = document.createElement("button");
  item.className = "cm-contextMenuItem";
  item.setAttribute("role", "menuitem");
  const shortcut = document.createElement("span");
  shortcut.className = "cm-contextMenuKey";
  shortcut.textContent = key;
  item.append(label, shortcut);
  return item;
}

/** A box like VS Code's hover: sections separated by rules, messages in the UI font, code in the editor's. */
const theme = EditorView.theme({
  ".cm-declaration": { backgroundColor: "color-mix(in srgb, var(--accent) 24%, transparent)", borderRadius: "2px" },
  ".cm-use": { backgroundColor: "color-mix(in srgb, var(--accent) 12%, transparent)", borderRadius: "2px" },
  // An image, which is drawn over the background color of the active line.
  ".cm-errorLine": {
    backgroundImage:
      "linear-gradient(color-mix(in srgb, var(--unsafe) 10%, transparent), color-mix(in srgb, var(--unsafe) 10%, transparent))",
  },
  ".cm-analysisError": {
    textDecoration: "underline wavy var(--unsafe)",
    textDecorationSkipInk: "none",
    textUnderlineOffset: "3px",
  },
  ".cm-tooltip.cm-tooltip-hover": {
    maxWidth: "500px",
    overflow: "hidden",
    color: "var(--text)",
    backgroundColor: "var(--surface)",
    border: "1px solid var(--border)",
    borderRadius: "6px",
    boxShadow: "0 4px 16px rgb(0 0 0 / 0.16)",
  },
  ".cm-hoverSection": { padding: "4px 8px", lineHeight: "1.5" },
  ".cm-hoverSection + .cm-hoverSection": { borderTop: "1px solid var(--border)" },
  ".cm-hoverError": { fontFamily: "var(--font-sans)", fontSize: "13px", whiteSpace: "pre-wrap" },
  ".cm-hoverCode": { fontFamily: "var(--font-mono)", fontSize: "13px", whiteSpace: "pre-wrap", overflowWrap: "anywhere" },
  ".cm-hoverGeneral": { opacity: "0.7" },
  ".cm-tooltip.cm-contextMenu": {
    padding: "4px",
    minWidth: "180px",
    color: "var(--text)",
    backgroundColor: "var(--surface)",
    border: "1px solid var(--border)",
    borderRadius: "6px",
    boxShadow: "0 4px 16px rgb(0 0 0 / 0.16)",
  },
  ".cm-contextMenuItem": {
    display: "flex",
    width: "100%",
    justifyContent: "space-between",
    gap: "24px",
    padding: "4px 8px",
    border: "none",
    borderRadius: "4px",
    color: "inherit",
    background: "none",
    font: "13px var(--font-sans)",
    textAlign: "left",
    cursor: "pointer",
  },
  ".cm-contextMenuItem:hover, .cm-contextMenuItem:focus-visible": {
    backgroundColor: "color-mix(in srgb, var(--accent) 16%, transparent)",
    outline: "none",
  },
  ".cm-contextMenuKey": { opacity: "0.6" },
});
