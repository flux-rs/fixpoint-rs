import type { Text } from "@codemirror/state";
import type { EditorView } from "@codemirror/view";
import { useEffect, useEffectEvent, useRef, useState } from "react";
import { Group, Panel, Separator } from "react-resizable-panels";
import { createEditor, goTo, mark, replaceText, setCloseParens, setDark, setVim } from "./editor";
import { EXAMPLES } from "./examples";
import { ResultPanel } from "./ResultPanel";
import { load, save } from "./storage";
import { useTheme } from "./theme";
import { ExampleMenu, Status, ThemeToggle, Toggle } from "./Toolbar";
import { type Report, Verifier } from "./verifier";

/** How long after the last change the text is saved, in milliseconds. */
const SAVE_DELAY = 300;

/** The end of a verification, and the text it is about. */
export interface Result {
  report: Report;
  doc: Text;
}

const verifier = new Verifier();

export function App() {
  const { theme, dark, setTheme } = useTheme();
  const [vim, setVimEnabled] = useState(() => load("vim") === "on");
  const [closeParens, setCloseParensEnabled] = useState(() => load("close-parens") !== "off");
  const [running, setRunning] = useState(false);
  const [result, setResult] = useState<Result | null>(null);
  /** Whether the text changed since the last verification. */
  const [changed, setChanged] = useState(false);
  const outdated = changed && result !== null;
  const parent = useRef<HTMLDivElement>(null);
  const editor = useRef<EditorView>(null);

  async function verify() {
    const view = editor.current;
    if (!view || running) return;
    const { doc } = view.state;
    const source = doc.toString();
    save("source", source);
    setRunning(true);
    const report = await verifier.verify(source);
    // The text can be edited while it is verified.
    const changed = !view.state.doc.eq(doc);
    if (!changed) mark(view, report);
    setRunning(false);
    setResult({ report, doc });
    setChanged(changed);
  }

  const onVerify = useEffectEvent(verify);
  const initialOptions = useEffectEvent(() => ({ source: load("source") ?? EXAMPLES[0].source, vim, closeParens, dark }));

  useEffect(() => {
    if (!parent.current) return;
    let timer: number | undefined;
    const view = createEditor({
      ...initialOptions(),
      parent: parent.current,
      onVerify: () => onVerify(),
      onChange: () => {
        setChanged(true);
        clearTimeout(timer);
        timer = window.setTimeout(saveNow, SAVE_DELAY);
      },
    });
    editor.current = view;

    function saveNow() {
      clearTimeout(timer);
      timer = undefined;
      save("source", view.state.doc.toString());
    }
    // Save what is still waiting to be saved. Otherwise leave it, since another tab may have saved its own text since.
    function flush() {
      if (timer !== undefined) saveNow();
    }
    window.addEventListener("pagehide", flush);
    return () => {
      window.removeEventListener("pagehide", flush);
      flush();
      view.destroy();
    };
  }, []);

  useEffect(() => {
    if (editor.current) setVim(editor.current, vim);
  }, [vim]);
  useEffect(() => {
    if (editor.current) setCloseParens(editor.current, closeParens);
  }, [closeParens]);
  useEffect(() => {
    if (editor.current) setDark(editor.current, dark);
  }, [dark]);

  return (
    <div className="flex h-dvh flex-col bg-background text-text">
      <header className="flex flex-wrap items-center gap-x-4 gap-y-2 border-b border-border px-4 py-2">
        <h1 className="font-semibold">fixpoint-rs</h1>
        <button
          type="button"
          onClick={running ? () => verifier.kill() : verify}
          title={running ? "Stop the verification" : "Verify (Ctrl+Enter or ⌘+Enter, or :w in vim mode)"}
          className={`h-8 w-20 cursor-pointer rounded-md text-sm font-medium text-white ${running ? "bg-kill hover:bg-kill-hover" : "bg-accent hover:bg-accent-hover"}`}
        >
          {running ? "Kill" : "Verify"}
        </button>
        <Status running={running} report={result?.report ?? null} outdated={outdated} />
        <div className="ml-auto flex flex-wrap items-center gap-2">
          <ExampleMenu
            onLoad={(source) => {
              if (!editor.current) return;
              replaceText(editor.current, source);
              if (!running) setResult(null);
            }}
          />
          <Toggle
            label="Vim"
            title="Vim keybindings"
            enabled={vim}
            onChange={(enabled) => {
              save("vim", enabled ? "on" : "off");
              setVimEnabled(enabled);
              editor.current?.focus();
            }}
          />
          <Toggle
            label="Close ( )"
            title="Close parentheses automatically"
            enabled={closeParens}
            onChange={(enabled) => {
              save("close-parens", enabled ? "on" : "off");
              setCloseParensEnabled(enabled);
              editor.current?.focus();
            }}
          />
          <ThemeToggle theme={theme} onChange={setTheme} />
        </div>
      </header>
      <Group orientation="vertical" className="min-h-0 flex-1">
        <Panel defaultSize="72%" minSize="20%">
          <div ref={parent} className="h-full" />
        </Panel>
        <Separator
          aria-label="Resize the results"
          className="h-1.5 border-y border-border bg-background hover:bg-accent focus-visible:bg-accent focus-visible:outline-none"
        />
        <Panel minSize="10%">
          <ResultPanel
            result={result}
            outdated={outdated}
            onGoTo={(span) => editor.current && goTo(editor.current, span)}
          />
        </Panel>
      </Group>
    </div>
  );
}
