import { spawn } from 'node:child_process';
import { once } from 'node:events';
import { createInterface } from 'node:readline';

export async function withServer(use: (port: number) => Promise<void>) {
  const child = spawn('bun', ['e2e/serve.ts'], { stdio: ['pipe', 'pipe', 'inherit'] });
  const exited = once(child, 'close');
  const output = createInterface({ input: child.stdout });
  try {
    const { value } = await output[Symbol.asyncIterator]().next();
    const port = Number(value);
    if (!Number.isInteger(port) || port < 1 || port > 65535) throw new Error('Workbench failed to start');
    await use(port);
  } finally {
    child.stdin.end();
    await exited;
  }
  const [code, signal] = await exited;
  if (code !== 0) throw new Error(`Workbench server exited with ${signal ?? code}`);
}
