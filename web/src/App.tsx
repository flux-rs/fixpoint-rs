import type { Text } from "@codemirror/state";
import type { EditorView } from "@codemirror/view";
import { useEffect, useEffectEvent, useRef, useState } from "react";
import { Group, Panel, Separator } from "react-resizable-panels";
import { reanalyze, setErrorLens } from "./analysis";
import { Analyzer } from "./analyzer";
import { createEditor, goTo, mark, replaceText, setCloseParens, setDark, setVim, unmark } from "./editor";
import { EXAMPLES } from "./examples";
import { ResultPanel } from "./ResultPanel";
import { SettingsMenu } from "./SettingsMenu";
import { clearLink, sharedSource } from "./share";
import { load, save } from "./storage";
import { useTheme } from "./theme";
import { ExampleMenu, ShareButton, Status } from "./Toolbar";
import { type Report, Verifier } from "./verifier";

/** How long after the last change the text is saved, in milliseconds. */
const SAVE_DELAY = 300;

/** The end of a verification, and the text it is about. */
export interface Result {
  report: Report;
  doc: Text;
}

const verifier = new Verifier();
const analyzer = new Analyzer();

export function App() {
  const { theme, dark, setTheme } = useTheme();
  const [vim, setVimEnabled] = useState(() => load("vim") === "on");
  const [closeParens, setCloseParensEnabled] = useState(() => load("close-parens") !== "off");
  const [compat, setCompat] = useState(() => load("compat") !== "off");
  const [errorLens, setErrorLensEnabled] = useState(() => load("error-lens") !== "off");
  const [running, setRunning] = useState(false);
  const [result, setResult] = useState<Result | null>(null);
  /** Whether the text changed since the last verification. */
  const [changed, setChanged] = useState(false);
  const outdated = changed && result !== null;
  /** Whether the page was opened with a link whose text can't be read. */
  const [badLink, setBadLink] = useState(false);
  const parent = useRef<HTMLDivElement>(null);
  const editor = useRef<EditorView>(null);

  async function verify() {
    const view = editor.current;
    if (!view || running) return;
    const { doc } = view.state;
    const source = doc.toString();
    setRunning(true);
    const report = await verifier.verify({ source, compat });
    // The text can be edited while it is verified.
    const changed = !view.state.doc.eq(doc);
    if (!changed) mark(view, report);
    setRunning(false);
    setResult({ report, doc });
    setChanged(changed);
  }

  /** Forgets the result, which is about the text before the one just loaded. */
  function forgetResult() {
    if (!running) setResult(null);
  }

  /** Dismisses the result, as if there had been no verification, and returns whether there was one. */
  function dismiss(): boolean {
    if (!result) return false;
    setResult(null);
    if (editor.current) unmark(editor.current);
    return true;
  }

  const onVerify = useEffectEvent(verify);
  const onDismiss = useEffectEvent(dismiss);
  const onAnalyze = useEffectEvent((source: string) => analyzer.analyze({ source, compat }));
  const onLoadText = useEffectEvent(forgetResult);
  const initialOptions = useEffectEvent(() => ({ source: load("source") ?? EXAMPLES[0].source, vim, closeParens, errorLens, dark }));

  useEffect(() => {
    if (!parent.current) return;
    let timer: number | undefined;
    let loadingShared = false;
    const view = createEditor({
      ...initialOptions(),
      parent: parent.current,
      onVerify: () => onVerify(),
      onDismiss: () => onDismiss(),
      analyze: (source) => onAnalyze(source),
      onChange: () => {
        setChanged(true);
        // A shared text replaces the saved one only once it is edited.
        if (loadingShared) return;
        clearLink();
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
    async function loadShared() {
      let source: string | null = null;
      let bad = false;
      try {
        source = await sharedSource();
      } catch {
        bad = true;
      }
      if (destroyed) return;
      setBadLink(bad);
      if (source === null || source === view.state.doc.toString()) return;
      flush();
      loadingShared = true;
      replaceText(view, source);
      loadingShared = false;
      onLoadText();
    }
    let destroyed = false;
    loadShared();
    // Opening another link in the same tab changes only the fragment.
    window.addEventListener("hashchange", loadShared);
    window.addEventListener("pagehide", flush);
    return () => {
      destroyed = true;
      window.removeEventListener("hashchange", loadShared);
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
    if (editor.current) setErrorLens(editor.current, errorLens);
  }, [errorLens]);
  useEffect(() => {
    if (editor.current) setDark(editor.current, dark);
  }, [dark]);
  useEffect(() => {
    if (editor.current) reanalyze(editor.current);
  }, [compat]);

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
        <div className="ml-auto flex min-w-0 items-center gap-2">
          <ExampleMenu
            onLoad={(source) => {
              if (!editor.current) return;
              replaceText(editor.current, source);
              forgetResult();
            }}
          />
          <ShareButton getSource={() => editor.current?.state.doc.toString() ?? ""} />
          <SettingsMenu
            vim={vim}
            onVimChange={(enabled) => {
              save("vim", enabled ? "on" : "off");
              setVimEnabled(enabled);
            }}
            closeParens={closeParens}
            onCloseParensChange={(enabled) => {
              save("close-parens", enabled ? "on" : "off");
              setCloseParensEnabled(enabled);
            }}
            compat={compat}
            onCompatChange={(enabled) => {
              save("compat", enabled ? "on" : "off");
              setCompat(enabled);
              // The result may have been different in the other mode.
              setChanged(true);
            }}
            errorLens={errorLens}
            onErrorLensChange={(enabled) => {
              save("error-lens", enabled ? "on" : "off");
              setErrorLensEnabled(enabled);
            }}
            theme={theme}
            onThemeChange={setTheme}
          />
        </div>
      </header>
      {badLink && (
        <p role="alert" className="flex items-center gap-4 border-b border-border px-4 py-1.5 text-sm text-unsafe">
          The text in this link can't be read. The link may have been cut off.
          <button type="button" onClick={() => setBadLink(false)} className="cursor-pointer text-muted underline">
            Dismiss
          </button>
        </p>
      )}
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
            vim={vim}
            onGoTo={(span) => editor.current && goTo(editor.current, span)}
            onDismiss={dismiss}
          />
        </Panel>
      </Group>
    </div>
  );
}
