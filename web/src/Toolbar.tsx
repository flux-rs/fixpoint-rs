import { type ReactNode, useEffect, useState } from "react";
import { EXAMPLES } from "./examples";
import { type Theme, THEMES } from "./theme";
import type { Report } from "./verifier";

const CONTROL = "h-8 rounded-md border border-border bg-surface text-sm";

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
      className={`${CONTROL} cursor-pointer px-2`}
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

interface ToggleProps {
  label: string;
  title: string;
  enabled: boolean;
  onChange: (enabled: boolean) => void;
}

/** A setting that is on or off. */
export function Toggle({ label, title, enabled, onChange }: ToggleProps) {
  return (
    <label className={`${CONTROL} flex cursor-pointer items-center gap-2 px-2.5`} title={title}>
      <input
        type="checkbox"
        checked={enabled}
        onChange={(event) => onChange(event.target.checked)}
        className="accent-accent"
      />
      {label}
    </label>
  );
}

const THEME_ICONS: Record<Theme, ReactNode> = {
  light: (
    <>
      <circle cx="8" cy="8" r="3" />
      <path d="M8 1v1.5M8 13.5V15M1 8h1.5M13.5 8H15M3 3l1 1M12 12l1 1M13 3l-1 1M4 12l-1 1" />
    </>
  ),
  dark: <path d="M13.5 9.5A6 6 0 0 1 6.5 2.5a6 6 0 1 0 7 7Z" />,
  system: <path d="M2 3h12v8H2zM5.5 14h5M8 11v3" />,
};

export function ThemeToggle({ theme, onChange }: { theme: Theme; onChange: (theme: Theme) => void }) {
  return (
    <fieldset aria-label="Theme" className={`${CONTROL} flex overflow-hidden`}>
      {THEMES.map((option) => (
        <label
          key={option}
          title={`${option[0]?.toUpperCase()}${option.slice(1)} theme`}
          className="flex w-8 cursor-pointer items-center justify-center text-muted hover:bg-hover has-checked:bg-hover has-checked:text-text has-focus-visible:outline-2 has-focus-visible:-outline-offset-2 has-focus-visible:outline-accent"
        >
          <input
            type="radio"
            name="theme"
            aria-label={option}
            checked={option === theme}
            onChange={() => onChange(option)}
            className="sr-only"
          />
          <Icon>{THEME_ICONS[option]}</Icon>
        </label>
      ))}
    </fieldset>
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
  const { text, icon, color } = verdict(report);
  return (
    <span className="flex items-center gap-1.5">
      <span className={`flex items-center gap-1 font-semibold ${color}`}>
        {icon && <Icon>{icon}</Icon>}
        {text}
      </span>
      {"ms" in report && <span className="text-muted tabular-nums">{duration(report.ms)}</span>}
      {outdated && <span className="text-muted">(outdated)</span>}
    </span>
  );
}

function verdict(report: Report): { text: string; icon?: ReactNode; color: string } {
  const cross = <path d="M4 4l8 8M12 4l-8 8" />;
  switch (report.kind) {
    case "safe":
      return { text: "Safe", icon: <path d="M3 8.5l3.5 3.5L13 4.5" />, color: "text-safe" };
    case "unsafe":
      return { text: "Unsafe", icon: cross, color: "text-unsafe" };
    case "error":
      return { text: "Error", icon: cross, color: "text-unsafe" };
    case "crash":
      return { text: "Solver crashed", icon: cross, color: "text-unsafe" };
    case "not-loaded":
      return { text: "Solver not loaded", icon: cross, color: "text-unsafe" };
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

function Icon({ children }: { children: ReactNode }) {
  return (
    <svg
      aria-hidden
      viewBox="0 0 16 16"
      className="size-4"
      fill="none"
      stroke="currentColor"
      strokeWidth="1.6"
      strokeLinecap="round"
      strokeLinejoin="round"
    >
      {children}
    </svg>
  );
}
