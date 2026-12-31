import { closeBrackets, closeBracketsKeymap } from "@codemirror/autocomplete";
import { defaultKeymap, history, historyKeymap, isolateHistory } from "@codemirror/commands";
import { highlightSelectionMatches, search, searchKeymap } from "@codemirror/search";
import { Compartment, EditorState, type Extension, Facet, Prec } from "@codemirror/state";
import { drawSelection, EditorView, highlightActiveLine, highlightActiveLineGutter, keymap, lineNumbers } from "@codemirror/view";
import { Vim, vim } from "@replit/codemirror-vim";
import { type Analyze, analysis, analysisErrors } from "./analysis";
import { language } from "./language";
import { type Mark, marks, setMarks } from "./marks";
import type { Report, Span } from "./verifier";

export interface EditorOptions {
  parent: Element;
  source: string;
  vim: boolean;
  /** Whether typing `(` inserts `)` too. */
  closeParens: boolean;
  dark: boolean;
  /** Called after each change of the text. */
  onChange: () => void;
  /** Called by Ctrl/Cmd+Enter, and by `:w` in vim mode. */
  onVerify: () => void;
  /**
   * Called by Escape, unless something else in the editor takes it or vim mode is on: dismisses the result of the
   * verification, and returns whether there was one, which Escape then does nothing else for.
   */
  onDismiss: () => boolean;
  /** Analyzes the text as it is written. */
  analyze: Analyze;
  /** Whether the errors of the analysis are shown as Error Lens shows them, or only underlined. */
  errorLens: boolean;
}

const vimMode = new Compartment();
const closingParens = new Compartment();
const darkMode = new Compartment();

/** The `onVerify` of an editor. */
const verifyCommand = Facet.define<() => void>();

function runVerifyCommand(view: EditorView): boolean {
  view.state.facet(verifyCommand).forEach((verify) => verify());
  return true;
}

Vim.defineEx("write", "w", (cm: { cm6: EditorView }) => runVerifyCommand(cm.cm6));

/** The `onDismiss` of an editor. */
const dismissCommand = Facet.define<() => boolean>();

function runDismissCommand(view: EditorView): boolean {
  return view.state.facet(dismissCommand).some((dismiss) => dismiss());
}

/** Escape dismisses the result, after everything else that takes it, such as the search panel and autocompletion. */
const dismissKey = Prec.low(keymap.of([{ key: "Escape", run: runDismissCommand }]));

const appearance = EditorView.theme({
  "&": { height: "100%", color: "var(--text)", backgroundColor: "var(--surface)", fontSize: "14px" },
  "&.cm-focused": { outline: "none" },
  ".cm-scroller": { fontFamily: "var(--font-mono)", lineHeight: "1.6" },
  ".cm-content": { caretColor: "var(--text)", padding: "8px 0" },
  ".cm-cursor": { borderLeftColor: "var(--text)" },
  ".cm-gutters": { color: "var(--muted)", backgroundColor: "var(--surface)", border: "none" },
  ".cm-lineNumbers .cm-gutterElement": { minWidth: "40px", paddingRight: "12px" },
  ".cm-activeLine, .cm-activeLineGutter": { backgroundColor: "var(--active-line)" },
  ".cm-panels": { color: "var(--text)", backgroundColor: "var(--background)" },
  ".cm-panels.cm-panels-bottom": { borderTop: "1px solid var(--border)" },
  ".cm-vim-panel": { fontFamily: "var(--font-mono)", padding: "2px 12px", minHeight: "1.7em" },
  ".cm-vim-panel input": { color: "inherit" },
});

/** Creates an editor in `parent`. */
export function createEditor(options: EditorOptions): EditorView {
  const { parent, source, onChange, onVerify, onDismiss } = options;
  const extensions = [
    verifyCommand.of(onVerify),
    dismissCommand.of(onDismiss),
    Prec.highest(keymap.of([{ key: "Mod-Enter", run: runVerifyCommand }])),
    // It must come before the other key bindings.
    vimMode.of(vimExtension(options.vim)),
    closingParens.of(closeParensExtension(options.closeParens)),
    darkMode.of(EditorView.darkTheme.of(options.dark)),
    lineNumbers(),
    marks(),
    analysis(options.analyze, options.errorLens),
    history(),
    drawSelection(),
    highlightActiveLine(),
    highlightActiveLineGutter(),
    highlightSelectionMatches(),
    search({ top: true }),
    // Tab isn't bound, so that it moves the focus out of the editor.
    keymap.of([...defaultKeymap, ...searchKeymap, ...historyKeymap]),
    language,
    appearance,
    EditorView.contentAttributes.of({
      "aria-label": "Constraint",
      // Turn off Grammarly, whose versions look at different attributes.
      "data-gramm": "false",
      "data-gramm_editor": "false",
      "data-enable-grammarly": "false",
    }),
    EditorView.updateListener.of((update) => {
      if (update.docChanged) onChange();
    }),
  ];
  return new EditorView({ parent, state: EditorState.create({ doc: source, extensions }) });
}

/** In vim mode, Escape is vim's, and doesn't dismiss the result. */
function vimExtension(enabled: boolean): Extension {
  return enabled ? vim({ status: true }) : dismissKey;
}

export function setVim(view: EditorView, enabled: boolean) {
  view.dispatch({ effects: vimMode.reconfigure(vimExtension(enabled)) });
}

/** With it, Backspace between the two parentheses deletes both. */
function closeParensExtension(enabled: boolean): Extension {
  return enabled ? [closeBrackets(), keymap.of(closeBracketsKeymap)] : [];
}

export function setCloseParens(view: EditorView, enabled: boolean) {
  view.dispatch({ effects: closingParens.reconfigure(closeParensExtension(enabled)) });
}

export function setDark(view: EditorView, dark: boolean) {
  view.dispatch({ effects: darkMode.reconfigure(EditorView.darkTheme.of(dark)) });
}

/** Replaces the whole text by `source`. Undoing once restores it. */
export function replaceText(view: EditorView, source: string) {
  view.dispatch({
    changes: { from: 0, to: view.state.doc.length, insert: source },
    selection: { anchor: 0 },
    scrollIntoView: true,
    annotations: isolateHistory.of("full"),
  });
  view.focus();
}

/**
 * Marks what `report` says is wrong, until the text changes, except an error that the analysis of the text already
 * marks. The report must be about the current text.
 */
export function mark(view: EditorView, report: Report) {
  view.dispatch({ effects: setMarks.of(wrongPieces(view, report)) });
}

/** Removes the marks of the last verification. */
export function unmark(view: EditorView) {
  view.dispatch({ effects: setMarks.of([]) });
}

function wrongPieces(view: EditorView, report: Report): Mark[] {
  switch (report.kind) {
    case "unsafe":
      return report.failures.map(({ span }) => ({ span }));
    case "error": {
      const { span, message } = report;
      if (!span) return [];
      const known = analysisErrors(view.state).some(
        (error) => error.message === message && error.span.start === span.start && error.span.end === span.end,
      );
      return known ? [] : [{ span, message }];
    }
    default:
      return [];
  }
}

/** Moves the cursor to the start of `span` and shows it. */
export function goTo(view: EditorView, { start }: Span) {
  view.dispatch({ selection: { anchor: start }, effects: EditorView.scrollIntoView(start, { y: "center" }) });
  view.focus();
}
