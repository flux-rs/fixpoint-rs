import { useEffect, useState, useSyncExternalStore } from "react";
import { load, save } from "./storage";

export const THEMES = ["light", "dark", "system"] as const;
export type Theme = (typeof THEMES)[number];

const systemDark = matchMedia("(prefers-color-scheme: dark)");

function subscribe(onChange: () => void) {
  systemDark.addEventListener("change", onChange);
  return () => systemDark.removeEventListener("change", onChange);
}

/** Returns the chosen theme, whether it is dark now, and a function to choose another, which is remembered. */
export function useTheme(): { theme: Theme; dark: boolean; setTheme: (theme: Theme) => void } {
  const [theme, setTheme] = useState(() => THEMES.find((theme) => theme === load("theme")) ?? "system");
  const system = useSyncExternalStore(subscribe, () => systemDark.matches);
  const dark = theme === "system" ? system : theme === "dark";
  useEffect(() => {
    document.documentElement.dataset.theme = dark ? "dark" : "light";
  }, [dark]);
  return {
    theme,
    dark,
    setTheme: (theme) => {
      save("theme", theme);
      setTheme(theme);
    },
  };
}
