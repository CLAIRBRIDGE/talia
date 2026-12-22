// Playwright owns Chromium and its temporary profile. The launcher holds the only
// writer on the worker's stdin. Even SIGKILL closes that pipe.
import { spawn } from 'node:child_process';
import { writeSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { chromium } from 'playwright';

type Ready = { endpoint: string; pid: number; folder: string };

if (import.meta.main) {
  const server = await chromium.launchServer({
    host: '127.0.0.1',
    // Browser.getBrowserCommandLine requires automation mode.
    args: ['--enable-automation', ...Bun.argv.slice(2)],
    timeout: 10_000,
  });
  try {
    const child = server.process();
    const folder = child.spawnargs
      .find((arg) => arg.startsWith('--user-data-dir='))
      ?.slice('--user-data-dir='.length);
    if (!folder || !child.pid) throw new Error('Missing Playwright browser identity');
    const ready: Ready = { endpoint: server.wsEndpoint(), pid: child.pid, folder };
    writeSync(1, `${JSON.stringify(ready)}\n`);
    await new Response(Bun.stdin.stream()).text();
  } catch (error) {
    // The owner can die while Chromium is still starting.
    if ((error as NodeJS.ErrnoException).code !== 'EPIPE') throw error;
  } finally {
    await server.close();
  }
}

async function ready(stream: NodeJS.ReadableStream): Promise<Ready> {
  const decoder = new TextDecoder();
  let message = '';
  for await (const chunk of stream) {
    message += decoder.decode(chunk as Uint8Array, { stream: true });
    if (message.includes('\n')) return JSON.parse(message);
  }
  throw new Error('Playwright launcher exited before reporting its browser');
}

type Options = { resolve?: Record<string, string>; size?: [number, number] };

// Node drives the page tests. Bun runs this same worker for the lifecycle tests.
export function startServer(options: Options = {}) {
  const rules = Object.entries(options.resolve ?? {})
    .map(([name, address]) => `MAP ${name} ${address}`)
    .join(', ');
  const [width, height] = options.size ?? [1400, 900];
  const child = spawn(
    process.versions.bun ? process.execPath : 'bun',
    [
      fileURLToPath(import.meta.url),
      `--window-size=${width},${height}`,
      ...(rules ? [`--host-resolver-rules=${rules}`] : []),
    ],
    { detached: true, stdio: ['pipe', 'pipe', 'inherit'] },
  );
  const exit = new Promise<Error | undefined>((resolve) => {
    child.once('error', resolve);
    child.once('exit', (code, signal) => {
      if (code === 0) resolve(undefined);
      else resolve(new Error(`Playwright launcher stopped: ${signal ?? code}`));
    });
  });
  return {
    worker: child.pid,
    ready: ready(child.stdout),
    close: async () => {
      child.stdin.end();
      const error = await exit;
      if (error) throw error;
    },
  };
}

export async function launch(options: Options = {}) {
  const { worker, ready, close } = startServer(options);
  try {
    const { endpoint, pid, folder } = await ready;
    if (!worker) throw new Error('Playwright launcher has no pid');
    const browser = await chromium.connect(endpoint, { timeout: 10_000 });
    return { browser, close, pid, folder, worker };
  } catch (error) {
    await close();
    throw error;
  }
}
