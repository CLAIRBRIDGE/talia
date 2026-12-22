/* Browsers give some APIs only to a secure context: https, or a page on localhost or a loopback address. A page that
   `talia serve --host` serves to another machine is plain http, so it has neither `crypto.randomUUID` nor
   `navigator.clipboard`. These helpers use the API when it is there and work without it. */

/** A random version-4 UUID. Without `crypto.randomUUID`, from 16 bytes of `crypto.getRandomValues`, which every
    context has. */
export function randomKey(source: Crypto = crypto): string {
  if (typeof source.randomUUID === 'function') return source.randomUUID();
  const bytes = source.getRandomValues(new Uint8Array(16));
  bytes[6] = ((bytes[6] as number) & 0x0f) | 0x40;
  bytes[8] = ((bytes[8] as number) & 0x3f) | 0x80;
  const hex = Array.from(bytes, (byte) => byte.toString(16).padStart(2, '0')).join('');
  return `${hex.slice(0, 8)}-${hex.slice(8, 12)}-${hex.slice(12, 16)}-${hex.slice(16, 20)}-${hex.slice(20)}`;
}

/** Puts `text` on the clipboard and says whether it did. Without `navigator.clipboard`, or when it refuses, it copies
    from a hidden text area with `document.execCommand('copy')`, which a click may do in any context. */
export async function copyText(text: string): Promise<boolean> {
  try {
    if (navigator.clipboard?.writeText) {
      await navigator.clipboard.writeText(text);
      return true;
    }
  } catch {
    // Refused, for example without the focus: the text area below may still work.
  }
  const area = document.createElement('textarea');
  area.value = text;
  area.setAttribute('readonly', '');
  area.style.position = 'fixed';
  area.style.opacity = '0';
  document.body.append(area);
  const focused = document.activeElement as HTMLElement | null;
  area.select();
  let copied = false;
  try {
    copied = document.execCommand('copy');
  } catch {
    copied = false;
  }
  area.remove();
  focused?.focus();
  return copied;
}
