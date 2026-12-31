import type { Text } from "@codemirror/state";
import { X } from "lucide-react";
import type { ReactNode } from "react";
import type { Result } from "./App";
import type { Failure, Span } from "./verifier";

interface Props {
  result: Result | null;
  /** Whether the text changed since it was verified. */
  outdated: boolean;
  /** Whether vim mode is on, where Escape doesn't dismiss the result. */
  vim: boolean;
  onGoTo: (span: Span) => void;
  onDismiss: () => void;
}

/** The details of the last verification, with a button that dismisses them. */
export function ResultPanel({ result, outdated, vim, onGoTo, onDismiss }: Props) {
  return (
    <section aria-label="Results" className="relative h-full bg-surface text-sm">
      <div className="h-full overflow-auto">
        {outdated && <p className="px-4 pt-3 pr-12 text-muted">The text has changed since this result.</p>}
        <div className={outdated ? "opacity-60" : undefined}>
          <Details result={result} outdated={outdated} onGoTo={onGoTo} />
        </div>
      </div>
      {result && (
        <button
          type="button"
          onClick={onDismiss}
          aria-label="Dismiss the result"
          title={vim ? "Dismiss the result" : "Dismiss the result (Esc)"}
          className="absolute top-2 right-3 flex size-7 cursor-pointer items-center justify-center rounded-md text-muted hover:bg-hover hover:text-text"
        >
          <X className="size-4" />
        </button>
      )}
    </section>
  );
}

function Details({ result, outdated, onGoTo }: Pick<Props, "result" | "outdated" | "onGoTo">) {
  if (!result) return <Message>Press Verify to check whether the constraint holds.</Message>;
  const { report, doc } = result;
  switch (report.kind) {
    case "safe":
      return <Message>Every head holds.</Message>;
    case "unsafe":
      return (
        <>
          <Message>{count(report.failures.length)} may not hold:</Message>
          <ul className="pb-2">
            {report.failures.map((failure) => (
              <li key={failure.span.start}>
                <Row doc={doc} span={failure.span} disabled={outdated} onGoTo={onGoTo}>
                  <Head doc={doc} failure={failure} />
                </Row>
              </li>
            ))}
          </ul>
        </>
      );
    case "error":
      if (!report.span) return <Message>{report.message}</Message>;
      return (
        // Room on the right for the button that dismisses the result.
        <div className="py-2 pr-8">
          <Row doc={doc} span={report.span} disabled={outdated} onGoTo={onGoTo}>
            <span className="whitespace-pre-wrap">{report.message}</span>
          </Row>
        </div>
      );
    case "crash":
      return (
        <Message>
          The solver stopped working, and was restarted. The constraint may be nested too deeply, or need too much
          memory.
          <Detail>{report.message}</Detail>
        </Message>
      );
    case "not-loaded":
      return (
        <Message>
          The solver couldn't be loaded. Check your connection and verify again. It needs at least Chrome 115, Firefox
          131 or Safari 18.4.
          <Detail>{report.message}</Detail>
        </Message>
      );
    case "killed":
      return <Message>You stopped the verification.</Message>;
  }
}

interface RowProps {
  doc: Text;
  span: Span;
  disabled: boolean;
  onGoTo: (span: Span) => void;
  children: ReactNode;
}

/** A place in `doc`, which clicking goes to. */
function Row({ doc, span, disabled, onGoTo, children }: RowProps) {
  return (
    <button
      type="button"
      disabled={disabled}
      onClick={() => onGoTo(span)}
      className="flex w-full items-baseline gap-4 px-4 py-1 text-left enabled:cursor-pointer enabled:hover:bg-hover"
    >
      <span className="min-w-12 shrink-0 text-right font-mono text-muted tabular-nums">
        {position(doc, span.start)}
      </span>
      {children}
    </button>
  );
}

function Head({ doc, failure: { span, tag } }: { doc: Text; failure: Failure }) {
  const text = doc.sliceString(span.start, span.end);
  return (
    <>
      <code className="truncate font-mono" title={text}>
        {text.replace(/\s+/g, " ")}
      </code>
      {tag !== undefined && (
        <span className="max-w-1/2 shrink-0 truncate rounded bg-hover px-1.5 text-xs/5 text-muted" title={tag}>
          {tag}
        </span>
      )}
    </>
  );
}

function Message({ children }: { children: ReactNode }) {
  // Room on the right for the button that dismisses the result.
  return <div className="max-w-prose py-3 pr-12 pl-4">{children}</div>;
}

function Detail({ children }: { children: ReactNode }) {
  return <code className="mt-2 block font-mono text-xs break-words text-muted">{children}</code>;
}

/** Returns `offset` as `line:column`, both from 1. The column counts Unicode characters. */
function position(doc: Text, offset: number): string {
  const line = doc.lineAt(offset);
  const column = [...line.text.slice(0, offset - line.from)].length + 1;
  return `${line.number}:${column}`;
}

function count(heads: number): string {
  return heads === 1 ? "1 head" : `${heads} heads`;
}
