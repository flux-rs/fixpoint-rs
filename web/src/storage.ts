/** What the page remembers between visits. */
type Key = "close-parens" | "compat" | "error-lens" | "source" | "theme" | "vim";

/** Returns what is saved under `key`, or `null` if there is nothing or the browser blocks storage. */
export function load(key: Key): string | null {
  try {
    return localStorage.getItem(`fixpoint.${key}`);
  } catch {
    return null;
  }
}

/** Saves `value` under `key`. Does nothing if storage is blocked or full. */
export function save(key: Key, value: string) {
  try {
    localStorage.setItem(`fixpoint.${key}`, value);
  } catch {
    // The page works without it.
  }
}
