/* Cross-view hover. An element that stands for a step, an action, a variable or a machine state carries `data-links`:
   tokens such as `step:3`, `action:buy`, `var:tickets` or `node:stage:Bought`, separated by spaces. While the pointer
   or keyboard focus is on one, every element that shares a token with it gets `data-hot`, and the styles light it.
   An element with `data-passive` lights with the others but never starts a hover: the pointer on it counts as being on
   the element around it. All of this is in the DOM, so a hover renders nothing. */

/** A name goes into a token URI-encoded, so a space, a colon, a quote or a backslash in it cannot split the token or end
    the selector that finds it. */
export const encodeName = (name: string): string => encodeURIComponent(name);

export const stepLink = (step: number): string => `step:${step}`;
export const actionLink = (name: string): string => `action:${encodeName(name)}`;
export const varLink = (name: string): string => `var:${encodeName(name)}`;
export const nodeLink = (machine: string, state: string): string =>
  `node:${encodeName(machine)}:${encodeName(state)}`;

/** The value of `data-links` for these tokens, or undefined when there are none, so React leaves the attribute out. */
export function joinLinks(...tokens: (string | null | undefined | false)[]): string | undefined {
  const kept = [...new Set(tokens.filter((token): token is string => !!token))];
  return kept.length ? kept.join(' ') : undefined;
}

export type Link =
  | { kind: 'step'; step: number }
  | { kind: 'action'; name: string }
  | { kind: 'var'; name: string }
  | { kind: 'node'; machine: string; state: string };

/** A token as the page writes it: a kind, then one or more encoded parts, each after a colon. */
const TOKEN = /^[a-z]+(:[\w%.!~*'()-]*)+$/;

/** Reads a token back, or null when it is not one the page writes. */
export function parseLink(token: string): Link | null {
  if (!TOKEN.test(token)) return null;
  const [kind, ...encoded] = token.split(':');
  let parts: string[];
  try {
    parts = encoded.map(decodeURIComponent);
  } catch {
    return null;
  }
  const [first, second] = parts;
  if (kind === 'step' && parts.length === 1 && /^\d+$/.test(first as string)) {
    return { kind, step: Number(first) };
  }
  if ((kind === 'action' || kind === 'var') && parts.length === 1) return { kind, name: first as string };
  if (kind === 'node' && parts.length === 2)
    return { kind, machine: first as string, state: second as string };
  return null;
}

/** The tokens of a `data-links` value. */
export const tokensOf = (value: string | null | undefined): string[] =>
  (value ?? '').split(/\s+/).filter(Boolean);

/** One selector for every element that carries at least one of `tokens`. `~=` matches a whole space-separated token.
    A token the page does not write is left out, so the selector is always valid; with none left it is empty. */
export function hotSelector(tokens: string[]): string {
  return [...new Set(tokens)]
    .filter((token) => TOKEN.test(token))
    .map((token) => `[data-links~="${token}"]`)
    .join(',');
}

const STARTS = '[data-links]:not([data-passive])';

/** Lights what shares a token with the element under the pointer or in focus, inside `root`. A pointer with a button
    down (a drag) or a touch changes nothing. */
export function installHover(root: HTMLElement): void {
  let source: Element | null = null;
  let lit: Element[] = [];
  let touch = false;

  const clear = () => {
    for (const element of lit) element.removeAttribute('data-hot');
    lit = [];
    source = null;
  };
  const lightFrom = (target: EventTarget | null) => {
    const from = target instanceof Element ? target.closest(STARTS) : null;
    if (from === source) return;
    clear();
    const selector = from ? hotSelector(tokensOf(from.getAttribute('data-links'))) : '';
    if (!from || !selector) return;
    source = from;
    lit = Array.from(root.querySelectorAll(selector));
    for (const element of lit) element.setAttribute('data-hot', '');
  };
  const still = (event: PointerEvent) => event.pointerType !== 'touch' && event.buttons === 0;

  root.addEventListener('pointerover', (event) => {
    if (still(event)) lightFrom(event.target);
  });
  root.addEventListener('pointerout', (event) => {
    if (still(event) && !event.relatedTarget) clear();
  });
  // A tap focuses what it taps. Focus that comes from a touch lights nothing, and the next key ends that.
  const page = root.ownerDocument;
  page.addEventListener(
    'pointerdown',
    (event) => {
      touch = event.pointerType === 'touch';
    },
    true,
  );
  page.addEventListener(
    'keydown',
    () => {
      touch = false;
    },
    true,
  );
  // After a click or a drag, the light follows the element the button came up on.
  root.addEventListener('pointerup', (event) => {
    if (event.pointerType !== 'touch') lightFrom(event.target);
  });
  root.addEventListener('focusin', (event) => {
    if (!touch) lightFrom(event.target);
  });
  root.addEventListener('focusout', (event) => {
    if (!touch && !event.relatedTarget) clear();
  });
}
