import { type EditorState, RangeSet, StateEffect, StateField } from "@codemirror/state";
import { Decoration, type DecorationSet, EditorView, GutterMarker, gutterLineClass, WidgetType } from "@codemirror/view";
import type { Span } from "./verifier";

/** A piece of the text to mark as wrong. */
export interface Mark {
  span: Span;
  /** Shown after the line where the span starts. */
  message?: string;
}

/** Replaces the marks. The spans must be about the current text. */
export const setMarks = StateEffect.define<Mark[]>();

/** Highlights the marks and the numbers of their lines, until the text changes. */
export function marks() {
  return [field, theme];
}

interface Value {
  text: DecorationSet;
  lineNumbers: RangeSet<GutterMarker>;
}

const NONE: Value = { text: Decoration.none, lineNumbers: RangeSet.empty };

const field = StateField.define<Value>({
  create: () => NONE,
  update(value, tr) {
    for (const effect of tr.effects) {
      if (effect.is(setMarks)) return build(tr.state, effect.value);
    }
    return tr.docChanged ? NONE : value;
  },
  provide: (field) => [
    EditorView.decorations.from(field, (value) => value.text),
    gutterLineClass.from(field, (value) => value.lineNumbers),
  ],
});

const highlight = Decoration.mark({ class: "cm-wrong" });

const wrongLine = new (class extends GutterMarker {
  elementClass = "cm-wrongLine";
})();

/** A message about what is wrong, shown after the end of a line. The theme of `marks` styles it. */
export class Message extends WidgetType {
  constructor(readonly message: string) {
    super();
  }

  eq(other: Message) {
    return other.message === this.message;
  }

  toDOM() {
    const element = document.createElement("span");
    element.className = "cm-wrongMessage";
    element.textContent = this.message;
    // Screen readers get it from the results, and here it would read as part of the text.
    element.ariaHidden = "true";
    return element;
  }

  /** Lets a click on the message move the cursor, as a click after the end of the line does. */
  ignoreEvent() {
    return false;
  }
}

function build({ doc }: EditorState, marks: Mark[]): Value {
  const text = marks.flatMap(({ span: { start, end }, message }) => {
    const ranges = start < end ? [highlight.range(start, end)] : [];
    if (message !== undefined) {
      const widget = new Message(message);
      ranges.push(Decoration.widget({ widget, side: 1 }).range(doc.lineAt(start).to));
    }
    return ranges;
  });
  const lines = new Set(marks.map(({ span }) => doc.lineAt(span.start).from));
  return {
    text: Decoration.set(text, true),
    lineNumbers: RangeSet.of([...lines].map((line) => wrongLine.range(line)), true),
  };
}

const theme = EditorView.theme({
  ".cm-wrong": {
    backgroundColor: "color-mix(in srgb, var(--unsafe) 12%, transparent)",
    borderBottom: "2px solid var(--unsafe)",
    borderRadius: "2px 2px 0 0",
  },
  ".cm-lineNumbers .cm-wrongLine": { color: "var(--unsafe)", fontWeight: "bold" },
  ".cm-wrongMessage": {
    display: "inline-block",
    maxWidth: "60ch",
    marginLeft: "3ch",
    overflow: "hidden",
    textOverflow: "ellipsis",
    whiteSpace: "nowrap",
    // As tall as the line, whose font is larger, so that it doesn't move the lines below.
    lineHeight: "calc(1.6em / 0.9)",
    verticalAlign: "top",
    color: "var(--unsafe)",
    fontFamily: "var(--font-sans)",
    fontSize: "0.9em",
  },
});
