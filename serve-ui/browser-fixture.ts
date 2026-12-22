// The test owns this process and can kill it without running a cleanup handler.
import type { Browser } from 'playwright';
import { withServer } from './e2e/start-server';
import { launch, startServer } from './playwright-server';

// Linux can show one process title instead of the individual launch arguments.
export async function profileArguments(browser: Browser) {
  const session = await browser.newBrowserCDPSession();
  try {
    const { arguments: args } = await session.send('Browser.getBrowserCommandLine');
    return args.filter((arg) => arg.startsWith('--user-data-dir='));
  } finally {
    await session.detach();
  }
}

if (import.meta.main) {
  const scenario = Bun.argv[2];
  if (scenario === 'early' || scenario === 'startup') {
    const { worker, ready } = startServer();
    if (scenario === 'early') {
      console.log(JSON.stringify({ worker }));
      process.kill(process.pid, 'SIGKILL');
    }
    // The server has created Chromium and its profile. Do not connect the client.
    const { pid, folder } = await ready;
    console.log(JSON.stringify({ worker, pid, folder }));
    await Bun.sleep(30_000);
  } else if (scenario === 'server') {
    await withServer(async (port) => {
      console.log(JSON.stringify({ port }));
      await Bun.sleep(30_000);
    });
  } else {
    const { browser, pid, folder, worker } = await launch();
    const page = await browser.newPage();
    await page.setContent('<title>ready</title>');
    console.log(
      JSON.stringify({
        pid,
        folder,
        worker,
        title: await page.title(),
        profiles: await profileArguments(browser),
      }),
    );
    // The parent verifies the live browser before letting this assertion fail.
    await new Response(Bun.stdin.stream()).text();
    throw new Error('failed before browser close');
  }
}
