/// <reference lib="webworker" />

import { type Api, fail, instantiate, parseBound, parseCheck } from './talia-core';
import type { Mock } from './talia-mock';

/* Runs the Talia wasm module off the main thread (lib/talia-wasm.ts). Messages in: `load {url, mock}` once, then
   `view`, `bound` or `check` with `{lane, files, scenario}` (check adds `options`). Messages out: `ready {ok, caps}`,
   then one `{type, lane, result}` per request. In development, `mock` names a stand-in for bound and check
   (lib/talia-mock.ts); production builds drop it. */

let api: Api | null = null;
let bytes: ArrayBuffer | null = null;
let mock: Mock | null = null;

self.onmessage = async (e: MessageEvent) => {
  const msg = e.data;
  if (msg.type === 'load') {
    try {
      const res = await fetch(msg.url);
      if (!res.ok) throw new Error(`${res.status}`);
      bytes = await res.arrayBuffer();
      api = await instantiate(bytes);
      if (process.env.NODE_ENV === 'development' && msg.mock)
        mock = (await import('./talia-mock')).createMock(msg.mock);
      const caps = { bound: !!(mock || api.bound), check: !!(mock || api.check), mock: mock ? msg.mock : null };
      self.postMessage({ type: 'ready', ok: true, caps });
    } catch {
      self.postMessage({ type: 'ready', ok: false, caps: null });
    }
    return;
  }
  if (!api) return;
  let result: unknown;
  try {
    if (msg.type === 'view') result = api.view(msg.files, msg.scenario);
    else if (msg.type === 'bound')
      result = mock
        ? parseBound(mock.bound(msg.files, msg.scenario))
        : (api.bound?.(msg.files, msg.scenario) ?? fail('This Talia build has no state bound.'));
    else if (msg.type === 'check')
      result = mock
        ? parseCheck(await mock.check(msg.files, msg.scenario, msg.options))
        : (api.check?.(msg.files, msg.scenario, msg.options) ?? fail('This Talia build cannot check in the browser.'));
    else return;
  } catch (err) {
    // A trap inside the module: report it like a diagnostic rather than leaving the page waiting, and start a fresh
    // instance, since a trapped one's memory can't be trusted.
    result = fail(`Talia stopped: ${String(err)}`);
    if (bytes) api = await instantiate(bytes);
  }
  self.postMessage({ type: msg.type, lane: msg.lane, result });
};
