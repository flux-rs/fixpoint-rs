/** Links that carry a source in their fragment, which browsers don't send to the server: `#code=`, then the source as
 *  UTF-8, compressed with DEFLATE and written in base64url. */

const PREFIX = "#code=";

/** Returns a link to this page with `source` in it. */
export async function linkTo(source: string): Promise<string> {
  const bytes = await pipe(source, new CompressionStream("deflate-raw"));
  let binary = "";
  for (const byte of bytes) binary += String.fromCharCode(byte);
  const code = btoa(binary).replaceAll("+", "-").replaceAll("/", "_").replaceAll("=", "");
  return pageUrl() + PREFIX + code;
}

/** Returns the source in the address of the page, or `null` if it has none. Fails if the link is damaged. */
export async function sharedSource(): Promise<string | null> {
  const { hash } = location;
  if (!hash.startsWith(PREFIX)) return null;
  const binary = atob(hash.slice(PREFIX.length).replaceAll("-", "+").replaceAll("_", "/"));
  const compressed = Uint8Array.from(binary, (char) => char.charCodeAt(0));
  const bytes = await pipe(compressed, new DecompressionStream("deflate-raw"));
  return new TextDecoder("utf-8", { fatal: true }).decode(bytes);
}

/** Shows `link` as the address of the page, without loading it. */
export function showLink(link: string) {
  history.replaceState(null, "", link);
}

/** Removes the source from the address of the page, if it has one. */
export function clearLink() {
  if (location.hash.startsWith(PREFIX)) showLink(pageUrl());
}

function pageUrl(): string {
  return location.href.split("#", 1)[0] ?? "";
}

async function pipe(data: BlobPart, transform: CompressionStream | DecompressionStream): Promise<Uint8Array> {
  const stream = new Blob([data]).stream().pipeThrough(transform);
  return new Uint8Array(await new Response(stream).arrayBuffer());
}
