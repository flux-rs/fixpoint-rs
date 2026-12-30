import { Check, Link, type LucideIcon, X } from "lucide-react";
import { useEffect, useState } from "react";
import { EXAMPLES } from "./examples";
import { linkTo, showLink } from "./share";
import type { Report } from "./verifier";

export const CONTROL = "h-8 rounded-md border border-border bg-surface text-sm";

/** The menu of examples. It keeps no selection, so the same example can be loaded again. */
export function ExampleMenu({ onLoad }: { onLoad: (source: string) => void }) {
  return (
    <select
      aria-label="Load an example"
      value=""
      onChange={(event) => {
        const example = EXAMPLES[Number(event.target.value)];
        if (example) onLoad(example.source);
      }}
      className={`${CONTROL} min-w-0 cursor-pointer px-2`}
    >
      <option value="" disabled>
        Load example…
      </option>
      {EXAMPLES.map(({ name }, index) => (
        <option key={name} value={index}>
          {name}
        </option>
      ))}
    </select>
  );
}

/** How long the button says that it copied the link, in milliseconds. */
const COPIED_DELAY = 2000;

/** Copies a link to the text, and shows it as the address of the page. */
export function ShareButton({ getSource }: { getSource: () => string }) {
  /** What the last click did. It is a new object for each click, so that each shows for the whole delay. */
  const [outcome, setOutcome] = useState<{ copied: boolean } | null>(null);
  useEffect(() => {
    if (!outcome) return;
    const hide = () => setOutcome(null);
    if (outcome.copied) {
      const timer = setTimeout(hide, COPIED_DELAY);
      return () => clearTimeout(timer);
    }
    // A failure needs the user to do something, so it stays until they go on.
    window.addEventListener("pointerdown", hide);
    window.addEventListener("keydown", hide);
    return () => {
      window.removeEventListener("pointerdown", hide);
      window.removeEventListener("keydown", hide);
    };
  }, [outcome]);

  async function share() {
    const source = getSource();
    const link = linkTo(source);
    let copied = true;
    try {
      // Safari allows copying only during the click, so the link is given as a promise.
      const text = link.then((link) => new Blob([link], { type: "text/plain" }));
      await navigator.clipboard.write([new ClipboardItem({ "text/plain": text })]);
    } catch {
      copied = false;
    }
    // The address must be that of the current text.
    if (getSource() === source) showLink(await link);
    setOutcome({ copied });
  }

  return (
    <div className="relative shrink-0">
      <button
        type="button"
        onClick={share}
        title="Copy a link to this text"
        className={`${CONTROL} flex cursor-pointer items-center gap-1.5 px-2.5 hover:bg-hover`}
      >
        {outcome?.copied ? <Check className="size-4 text-safe" /> : <Link className="size-4" />}
        Share
      </button>
      {/* It is always there, since screen readers announce only changes to an element they know. */}
      <div
        role="status"
        className={`pointer-events-none absolute top-full right-0 z-1000 mt-1.5 w-max max-w-60 rounded-md bg-text px-2.5 py-1 text-sm text-surface shadow-lg transition-opacity ${outcome ? "opacity-100" : "opacity-0"}`}
      >
        {outcome && (outcome.copied ? "Link copied" : "Couldn't copy. The link is in the address bar.")}
      </div>
    </div>
  );
}

/** The outcome in a few words, or the time that the current verification has taken. */
export function Status({ running, report, outdated }: { running: boolean; report: Report | null; outdated: boolean }) {
  return (
    <div className="flex items-center gap-2 text-sm">
      <div role="status" className={outdated ? "opacity-60" : undefined}>
        {running ? "Verifying…" : report && <Verdict report={report} outdated={outdated} />}
      </div>
      {running && <Elapsed />}
    </div>
  );
}

function Verdict({ report, outdated }: { report: Report; outdated: boolean }) {
  const { text, icon: Icon, color } = verdict(report);
  return (
    <span className="flex items-center gap-1.5">
      <span className={`flex items-center gap-1 font-semibold ${color}`}>
        {Icon && <Icon className="size-4" />}
        {text}
      </span>
      {"ms" in report && <span className="text-muted tabular-nums">{duration(report.ms)}</span>}
      {outdated && <span className="text-muted">(outdated)</span>}
    </span>
  );
}

function verdict(report: Report): { text: string; icon?: LucideIcon; color: string } {
  switch (report.kind) {
    case "safe":
      return { text: "Safe", icon: Check, color: "text-safe" };
    case "unsafe":
      return { text: "Unsafe", icon: X, color: "text-unsafe" };
    case "error":
      return { text: "Error", icon: X, color: "text-unsafe" };
    case "crash":
      return { text: "Solver crashed", icon: X, color: "text-unsafe" };
    case "not-loaded":
      return { text: "Solver not loaded", icon: X, color: "text-unsafe" };
    case "killed":
      return { text: "Killed", color: "text-muted" };
  }
}

/** The time since it was first shown. Screen readers skip it, since it changes constantly. */
function Elapsed() {
  const [ms, setMs] = useState(0);
  useEffect(() => {
    const start = performance.now();
    const timer = setInterval(() => setMs(performance.now() - start), 100);
    return () => clearInterval(timer);
  }, []);
  return (
    <span aria-hidden className="text-muted tabular-nums">
      {(ms / 1000).toFixed(1)} s
    </span>
  );
}

function duration(ms: number): string {
  return ms < 1000 ? `${Math.max(1, Math.round(ms))} ms` : `${(ms / 1000).toFixed(1)} s`;
}
