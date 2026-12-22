import type { BoundResult, Caps, CheckOptions, CheckResult, SourceFile, ViewResult } from './talia-core';
import { CHECK_DEFAULTS, TALIA_LIVE, TALIA_WASM_URL } from './talia-core';

/* The page's side of the Talia wasm module: it starts lib/talia.worker.ts. The module's own code is in lib/talia-core.ts,
   which the worker imports. The worker must not import this file: a cycle through `new Worker` stops `next build`. */

export * from './talia-core';

/* ---------- On the page ---------- */

type Started = { worker: Worker; ready: Promise<Caps | null> };

/** The dev stand-in for bound and check (lib/talia-mock.ts): `?talia-mock=<mode>` in development only. */
function mockMode(): string | null {
  if (process.env.NODE_ENV !== 'development') return null;
  return new URLSearchParams(globalThis.location?.search ?? '').get('talia-mock');
}

function start(url: string, mock: string | null): Started {
  const worker = new Worker(new URL('./talia.worker.ts', import.meta.url), { type: 'module' });
  const ready = new Promise<Caps | null>((resolve) => {
    worker.addEventListener('message', (e) => e.data.type === 'ready' && resolve(e.data.ok ? e.data.caps : null), {
      once: true,
    });
    worker.addEventListener('error', () => resolve(null), { once: true });
  });
  worker.postMessage({ type: 'load', url, mock });
  return { worker, ready };
}

let nextLane = 0;

/** One kind of request on a worker. Only the latest request is answered: one call runs at a time, and requests made
    while it runs collapse into the newest, so a caller never sees an answer for text that's already been replaced.
    The lane id keeps two components sharing the worker from taking each other's answers. */
function lane<R>(w: Worker, type: string, onResult: (r: R, files: SourceFile[], scenario?: string) => void) {
  type Job = { files: SourceFile[]; scenario?: string };
  const id = nextLane++;
  let running: Job | null = null;
  let pending: Job | null = null;
  const send = (job: Job) => {
    running = job;
    w.postMessage({ type, lane: id, ...job });
  };
  const onMessage = (e: MessageEvent) => {
    if (e.data.type !== type || e.data.lane !== id || !running) return;
    const done = running;
    running = null;
    // A newer text is waiting: this answer is already stale.
    if (pending) {
      const next = pending;
      pending = null;
      send(next);
    } else onResult(e.data.result, done.files, done.scenario);
  };
  w.addEventListener('message', onMessage);
  return {
    request(files: SourceFile[], scenario?: string) {
      if (running) pending = { files, scenario };
      else send({ files, scenario });
    },
    dispose: () => w.removeEventListener('message', onMessage),
  };
}

export type Talia = {
  caps: Caps;
  /** Ask for the view of `files`; answered through `onResult`. */
  request(files: SourceFile[], scenario?: string): void;
  /** Ask for the state bound; answered through `onBound`. Only when `caps.bound`. */
  requestBound(files: SourceFile[], scenario?: string): void;
  dispose(): void;
};

let shared: Started | null = null;

/** Starts the shared worker and loads the module once. Resolves to null when the module isn't there or doesn't load,
    so callers keep the view generated ahead of time. `mock` and `url` are for tests; the page leaves them out. */
export async function loadTalia(
  onResult: (r: ViewResult, files: SourceFile[]) => void,
  options: {
    onBound?: (r: BoundResult, files: SourceFile[], scenario?: string) => void;
    url?: string;
    mock?: string | null;
  } = {},
): Promise<Talia | null> {
  if (!TALIA_LIVE) return null;
  if (!shared) shared = start(options.url ?? TALIA_WASM_URL, options.mock ?? mockMode());
  const { worker, ready } = shared;
  const caps = await ready;
  if (!caps) return null;
  const view = lane<ViewResult>(worker, 'view', onResult);
  const bound = lane<BoundResult>(worker, 'bound', (r, files, scenario) => options.onBound?.(r, files, scenario));
  return {
    caps,
    request: view.request,
    requestBound(files, scenario) {
      if (caps.bound) bound.request(files, scenario);
    },
    dispose() {
      view.dispose();
      bound.dispose();
    },
  };
}

/** How a check ended without a report: stopped by the page, past the backstop, no W1 in this wasm, or the worker
    died. */
export type StopReason = 'cancelled' | 'timeout' | 'unavailable' | 'crashed';
export type CheckRunResult = CheckResult | { ok: false; stopped: StopReason };
export type CheckRun = { result: Promise<CheckRunResult>; cancel(): void };

/** How long past max_millis the page waits before it terminates the worker. The engine stops itself at max_millis
    with an Incomplete report; this only catches a call that doesn't come back at all. */
export const BACKSTOP_MS = 3_000;

let checker: Started | null = null;
let cancelCurrent: (() => void) | null = null;

/** Runs `talia check` in its own worker, so the view keeps answering meanwhile. One check at a time: starting a new
    one cancels the old. Cancelling terminates the worker, the only way to stop a wasm call; the next run starts a
    fresh one. */
export function runCheck(
  files: SourceFile[],
  options: Partial<CheckOptions> & { scenario?: string; url?: string; mock?: string | null } = {},
): CheckRun {
  const o: CheckOptions = {
    maxStates: options.maxStates ?? CHECK_DEFAULTS.maxStates,
    maxMillis: options.maxMillis ?? CHECK_DEFAULTS.maxMillis,
    graph: options.graph ?? CHECK_DEFAULTS.graph,
  };
  for (const [name, v] of [
    ['maxStates', o.maxStates],
    ['maxMillis', o.maxMillis],
  ] as const) {
    if (!Number.isInteger(v) || v < 1 || v > 0xffff_ffff) throw new RangeError(`${name} must be 1 to 2^32-1, not ${v}`);
  }
  if (!TALIA_LIVE) return { result: Promise.resolve({ ok: false, stopped: 'unavailable' }), cancel() {} };
  cancelCurrent?.();
  if (!checker) checker = start(options.url ?? TALIA_WASM_URL, options.mock ?? mockMode());
  const { worker, ready } = checker;
  const id = nextLane++;
  let done = false;
  let timer: ReturnType<typeof setTimeout> | undefined;
  let settle: (r: CheckRunResult) => void = () => {};
  const result = new Promise<CheckRunResult>((resolve) => {
    settle = resolve;
  });
  const onMessage = (e: MessageEvent) => {
    if (e.data.type === 'check' && e.data.lane === id) finish(e.data.result, false);
  };
  const onError = () => finish({ ok: false, stopped: 'crashed' }, true);
  const finish = (r: CheckRunResult, kill: boolean) => {
    if (done) return;
    done = true;
    clearTimeout(timer);
    worker.removeEventListener('message', onMessage);
    worker.removeEventListener('error', onError);
    if (kill) {
      worker.terminate();
      if (checker?.worker === worker) checker = null;
    }
    if (cancelCurrent === cancel) cancelCurrent = null;
    settle(r);
  };
  const cancel = () => finish({ ok: false, stopped: 'cancelled' }, true);
  cancelCurrent = cancel;
  ready.then((caps) => {
    if (done) return;
    if (!caps?.check) return finish({ ok: false, stopped: 'unavailable' }, false);
    worker.addEventListener('message', onMessage);
    worker.addEventListener('error', onError);
    worker.postMessage({ type: 'check', lane: id, files, scenario: options.scenario, options: o });
    timer = setTimeout(() => finish({ ok: false, stopped: 'timeout' }, true), o.maxMillis + BACKSTOP_MS);
  });
  return { result, cancel };
}
