import { expect, test } from 'bun:test';
import { existsSync, mkdtempSync, readdirSync, rmdirSync, unlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { profileArguments } from './browser-fixture';
import { launch } from './playwright-server';

function alive(pid: number) {
  try {
    return process.kill(pid, 0);
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ESRCH') return false;
    throw error;
  }
}

function verifyProfile(pid: number, folder: string) {
  expect(pid).toBeGreaterThan(1);
  expect(alive(pid)).toBe(true);
  expect(alive(-pid)).toBe(true);
  expect(readdirSync(folder)).toContain('Default');
}

async function until(done: () => boolean) {
  const end = Date.now() + 5_000;
  while (!done() && Date.now() < end) await Bun.sleep(25);
}

async function withBrowser(check: (running: Awaited<ReturnType<typeof launch>>) => Promise<void>) {
  const running = await launch();
  const failures: unknown[] = [];
  try {
    verifyProfile(running.pid, running.folder);
    expect(await profileArguments(running.browser)).toEqual([`--user-data-dir=${running.folder}`]);
    await check(running);
  } catch (error) {
    failures.push(error);
  }
  try {
    await running.close();
    expect(alive(running.worker)).toBe(false);
    expect(alive(-running.pid)).toBe(false);
    expect(existsSync(running.folder)).toBe(false);
  } catch (error) {
    failures.push(error);
  }
  if (failures.length) throw new AggregateError(failures, 'Browser assertions or shutdown failed');
}

test('closing one Playwright server leaves another browser and its profile intact', async () => {
  await withBrowser(async (other) => {
    await withBrowser(async (first) => {
      expect(first.folder).not.toBe(other.folder);
    });
    verifyProfile(other.pid, other.folder);
    expect(await (await other.browser.newPage()).title()).toBe('');
  });
}, 30_000);

const cases = {
  SIGKILL: 'owner SIGKILL closes Chromium and removes its real profile',
  SIGTERM: 'owner SIGTERM closes Chromium and removes its real profile',
  throw: 'a thrown test closes Chromium and removes its real profile',
  early: 'owner SIGKILL without waiting for startup leaves no worker or profile',
  startup: 'owner SIGKILL after Chromium starts but before the client connects removes the real profile',
  server: 'owner SIGKILL releases the workbench HTTP port',
};

type Identity = {
  worker?: number;
  pid?: number;
  folder?: string;
  profiles?: string[];
  port?: number;
  title?: string;
};

for (const [scenario, name] of Object.entries(cases)) {
  test(name, async () => {
    const root = mkdtempSync(join(tmpdir(), 'workbench-'));
    const unrelated = join(root, 'unrelated');
    writeFileSync(unrelated, 'keep');
    const child = Bun.spawn([process.execPath, join(import.meta.dir, 'browser-fixture.ts'), scenario], {
      env: { ...process.env, TMPDIR: root },
      stdin: 'pipe',
      stdout: 'pipe',
      stderr: 'pipe',
      timeout: 20_000,
      killSignal: 'SIGKILL',
    });
    let errors = '',
      drained = false;
    // The worker inherits stderr and can outlive the owner.
    void (async () => {
      for await (const chunk of child.stderr)
        errors = (errors + new TextDecoder().decode(chunk)).slice(-1024);
      drained = true;
    })();
    const failures: unknown[] = [];
    let owner: Identity = {};
    try {
      const { value } = await child.stdout.getReader().read();
      if (!value) throw new Error('Owner stopped before reporting its resources');
      owner = JSON.parse(new TextDecoder().decode(value));
      const { pid, folder, worker, profiles, port, title } = owner;
      if (scenario === 'server') {
        const url = `http://127.0.0.1:${port}`;
        expect((await fetch(url)).status).toBe(200);
        child.kill('SIGKILL');
      } else if (scenario !== 'early') {
        if (!pid || !worker || !folder)
          throw new Error('Playwright did not report a real browser and profile');
        expect(alive(worker)).toBe(true);
        expect(dirname(folder)).toBe(root);
        verifyProfile(pid, folder);
        if (scenario !== 'startup') {
          expect(title).toBe('ready');
          expect(profiles).toEqual([`--user-data-dir=${folder}`]);
        }
        if (scenario === 'throw') child.stdin.end();
        else child.kill(scenario === 'SIGTERM' ? 'SIGTERM' : 'SIGKILL');
      } else expect(worker).toBeDefined();
      await child.exited;
      if (scenario === 'throw') expect(child.exitCode).toBe(1);
      else expect(child.signalCode).toBe(scenario === 'SIGTERM' ? 'SIGTERM' : 'SIGKILL');
    } catch (error) {
      failures.push(error);
    }
    // Check shutdown even when an assertion above failed. Only remove our sentinel
    // and an empty directory. A leaked browser profile must be left for diagnosis.
    if (child.exitCode === null && child.signalCode === null) child.kill('SIGKILL');
    await child.exited;
    const { pid, worker, folder, port } = owner;
    const gone = () =>
      drained && (!worker || !alive(worker)) && (!pid || !alive(-pid)) && (!folder || !existsSync(folder));
    await until(gone);
    const entries = readdirSync(root);
    if (!gone() || entries.length !== 1 || entries[0] !== 'unrelated') {
      failures.push(
        new Error(
          `Cleanup failed: ${JSON.stringify({ root, pid, worker, workerAlive: worker && alive(worker), group: pid && alive(-pid), entries: entries.slice(0, 12).map((name) => name.slice(0, 80)), drained, errors })}`,
        ),
      );
    } else {
      unlinkSync(unrelated);
      rmdirSync(root);
    }
    if (port) {
      try {
        const replacement = Bun.serve({ hostname: '127.0.0.1', port, fetch: () => new Response() });
        replacement.stop(true);
      } catch (error) {
        failures.push(error);
      }
    }
    if (scenario === 'throw' ? !errors.includes('failed before browser close') : errors)
      failures.push(new Error(`Unexpected fixture stderr: ${JSON.stringify(errors)}`));
    if (failures.length) throw new AggregateError(failures, 'Workbench lifecycle failed');
  }, 30_000);
}
