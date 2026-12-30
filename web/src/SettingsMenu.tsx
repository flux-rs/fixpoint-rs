import { type LucideIcon, Monitor, Moon, Settings, Sun } from "lucide-react";
import { type ReactNode, type ToggleEvent, useRef } from "react";
import { type Theme, THEMES } from "./theme";
import { CONTROL } from "./Toolbar";

/** The width of the menu, and the least space to the edge of the window, in pixels. */
const WIDTH = 344;
const MARGIN = 8;

interface Props {
  vim: boolean;
  onVimChange: (enabled: boolean) => void;
  closeParens: boolean;
  onCloseParensChange: (enabled: boolean) => void;
  compat: boolean;
  onCompatChange: (enabled: boolean) => void;
  errorLens: boolean;
  onErrorLensChange: (enabled: boolean) => void;
  theme: Theme;
  onThemeChange: (theme: Theme) => void;
}

/** A button that opens a menu of settings, which apply at once. Escape or a click outside closes it. */
export function SettingsMenu(props: Props) {
  const button = useRef<HTMLButtonElement>(null);

  /** Puts the menu under the button, since the browser shows it above the page, at no particular place. */
  function place(event: ToggleEvent<HTMLDivElement>) {
    if (event.newState !== "open" || !button.current) return;
    const { bottom, right } = button.current.getBoundingClientRect();
    const { style } = event.currentTarget;
    style.top = `${bottom + 6}px`;
    style.left = `${Math.max(MARGIN, right - WIDTH)}px`;
  }

  return (
    <>
      <button
        ref={button}
        type="button"
        popoverTarget="settings"
        aria-label="Settings"
        title="Settings"
        className={`${CONTROL} flex w-8 shrink-0 cursor-pointer items-center justify-center hover:bg-hover`}
      >
        <Settings className="size-4" />
      </button>
      <div
        id="settings"
        popover="auto"
        role="dialog"
        aria-label="Settings"
        onBeforeToggle={place}
        style={{ width: WIDTH }}
        className="fixed inset-auto m-0 rounded-lg border border-border bg-surface p-2 text-sm text-text shadow-lg"
      >
        <Toggle enabled={props.vim} onChange={props.onVimChange}>
          Vim keybindings
        </Toggle>
        <Toggle enabled={props.closeParens} onChange={props.onCloseParensChange}>
          Close parentheses automatically
        </Toggle>
        <Toggle enabled={props.errorLens} onChange={props.onErrorLensChange}>
          Show errors at the end of the line
        </Toggle>
        <Toggle enabled={props.compat} onChange={props.onCompatChange}>
          liquid-fixpoint compatibility mode
        </Toggle>
        <ThemeChoice theme={props.theme} onChange={props.onThemeChange} />
      </div>
    </>
  );
}

interface ToggleProps {
  enabled: boolean;
  onChange: (enabled: boolean) => void;
  children: ReactNode;
}

/** A setting that is on or off, shown as a switch. */
function Toggle({ enabled, onChange, children }: ToggleProps) {
  return (
    <label className="flex cursor-pointer items-center justify-between gap-4 rounded px-2 py-1.5 hover:bg-hover">
      {children}
      <input
        type="checkbox"
        role="switch"
        checked={enabled}
        onChange={(event) => onChange(event.target.checked)}
        className="relative h-5 w-9 shrink-0 cursor-pointer appearance-none rounded-full bg-switch-off transition-colors before:absolute before:top-0.5 before:left-0.5 before:size-4 before:rounded-full before:bg-white before:shadow-sm before:transition-transform checked:bg-accent checked:before:translate-x-4 focus-visible:outline-2 focus-visible:outline-offset-2 focus-visible:outline-accent"
      />
    </label>
  );
}

const THEME_LABELS: Record<Theme, { name: string; icon: LucideIcon }> = {
  light: { name: "Light", icon: Sun },
  dark: { name: "Dark", icon: Moon },
  system: { name: "System", icon: Monitor },
};

function ThemeChoice({ theme, onChange }: { theme: Theme; onChange: (theme: Theme) => void }) {
  return (
    <fieldset className="mt-1 border-t border-border px-2 pt-2 pb-1">
      <legend className="sr-only">Theme</legend>
      <div className="flex items-center justify-between gap-4">
        <span aria-hidden>Theme</span>
        <div className="flex overflow-hidden rounded-md border border-border">
          {THEMES.map((option) => {
            const { name, icon: Icon } = THEME_LABELS[option];
            return (
              <label
                key={option}
                className="flex cursor-pointer items-center gap-1.5 px-2 py-1 text-muted hover:bg-hover has-checked:bg-hover has-checked:font-medium has-checked:text-text has-focus-visible:outline-2 has-focus-visible:-outline-offset-2 has-focus-visible:outline-accent"
              >
                <input
                  type="radio"
                  name="theme"
                  value={option}
                  checked={option === theme}
                  onChange={() => onChange(option)}
                  className="sr-only"
                />
                <Icon className="size-4" />
                {name}
              </label>
            );
          })}
        </div>
      </div>
    </fieldset>
  );
}
