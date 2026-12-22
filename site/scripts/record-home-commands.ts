// The specimens of the home page's commands (components/home/commands.tsx): what each command of talia gives for the
// TCP model, as components/home/commands-data.json. scripts/record-talia.ts calls this, so `talia:record` writes the
// file and `talia:verify` compares it with what the binary gives today.
//
// handshake.tal is the text of the record home-handshake: tcp.tal with the goal both_established before it.
import { spawn, spawnSync } from 'node:child_process';
import { mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { GOAL_NAME, HANDSHAKE_CHECK, HANDSHAKE_FILE, handshakeText } from '../lib/home-handshake-goal';

/** The part of tcp.tal that the language server's specimen shows, and the two places it asks about. */
const LSP = {
  first: 89,
  last: 98,
  faultLine: 96,
  faultFrom: '= True',
  faultTo: '= 3',
  hoverLine: 92,
  hoverWord: 'after',
};
/** The part of the TLA+ module that the specimen of compile shows: the action active_open. */
const TLA_ACTION = 'action_active_open(';
/** The seconds that the MCP check gets. */
const MCP_SECONDS = 5;

type Message = { id?: number; method?: string; result?: unknown; params?: unknown };

/** Runs `body` in a new folder that holds `files`, and removes the folder. */
async function inFolder<T>(files: Record<string, string>, body: (dir: string) => T | Promise<T>): Promise<T> {
  const dir = mkdtempSync(join(tmpdir(), 'talia-home-'));
  try {
    for (const [name, text] of Object.entries(files)) writeFileSync(join(dir, name), text);
    return await body(dir);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

function run(bin: string, dir: string, args: string[]): string {
  const r = spawnSync(bin, args, { cwd: dir, encoding: 'utf8', maxBuffer: 1 << 26 });
  if (r.error) throw r.error;
  return r.stdout;
}

/** A session with a talia server on standard input and output. `framed`: the Content-Length frames of the Language
    Server Protocol; else one JSON message on each line, as talia mcp speaks. */
function session(bin: string, args: string[], dir: string, framed: boolean) {
  const child = spawn(bin, args, { cwd: dir, stdio: ['pipe', 'pipe', 'ignore'] });
  let buffer = Buffer.alloc(0);
  const got: Message[] = [];
  let wake: (() => void) | null = null;
  child.stdout.on('data', (chunk: Buffer) => {
    buffer = Buffer.concat([buffer, chunk]);
    for (;;) {
      if (framed) {
        const head = buffer.indexOf('\r\n\r\n');
        if (head < 0) break;
        const length = Number(/content-length: *(\d+)/i.exec(buffer.subarray(0, head).toString())?.[1]);
        if (buffer.length < head + 4 + length) break;
        got.push(JSON.parse(buffer.subarray(head + 4, head + 4 + length).toString()));
        buffer = buffer.subarray(head + 4 + length);
      } else {
        const end = buffer.indexOf('\n');
        if (end < 0) break;
        got.push(JSON.parse(buffer.subarray(0, end).toString()));
        buffer = buffer.subarray(end + 1);
      }
    }
    wake?.();
  });
  const send = (m: object) => {
    const text = JSON.stringify({ jsonrpc: '2.0', ...m });
    child.stdin.write(framed ? `Content-Length: ${Buffer.byteLength(text)}\r\n\r\n${text}` : `${text}\n`);
  };
  /** The first message that `is` accepts, or an error after `seconds`. */
  const wait = async (is: (m: Message) => boolean, seconds: number, what: string): Promise<Message> => {
    const until = Date.now() + seconds * 1000;
    for (;;) {
      const found = got.find(is);
      if (found) return found;
      const left = until - Date.now();
      if (left <= 0) throw new Error(`talia ${args[0]} gave no ${what} in ${seconds} s`);
      await new Promise<void>((resolve) => {
        const timer = setTimeout(resolve, left);
        wake = () => {
          clearTimeout(timer);
          resolve();
        };
      });
    }
  };
  return { send, wait, stop: () => child.kill() };
}

export async function homeCommands(bin: string, tcp: string): Promise<string> {
  const handshake = handshakeText(tcp);
  const lines = tcp.split('\n');

  // check: the standard output for the goal, from the line of its spec to the line that says the trace was replayed.
  const checkArgs = [
    'check',
    HANDSHAKE_FILE,
    '--deterministic',
    '--max-states',
    `${HANDSHAKE_CHECK.maxStates}`,
    '--max-millis',
    `${HANDSHAKE_CHECK.maxMillis}`,
  ];
  const checkOut = await inFolder({ [HANDSHAKE_FILE]: handshake }, (dir) => run(bin, dir, checkArgs).split('\n'));
  const from = checkOut.findIndex((l) => l.startsWith(`${HANDSHAKE_FILE}, spec handshake`));
  const to = checkOut.findIndex((l) => l.includes('trace replayed'));
  if (from < 0 || to < from) throw new Error(`talia check gave no replayed trace for ${GOAL_NAME}`);

  // lsp: the diagnostic of the file with one value made wrong, and the hover text of the file as it is.
  const fault = lines[LSP.faultLine - 1];
  if (!fault?.includes(LSP.faultFrom) || !lines[LSP.hoverLine - 1]?.includes(LSP.hoverWord))
    throw new Error('tcp.tal changed: the lines of the language server specimen are not where LSP says');
  const wrong = [...lines];
  wrong[LSP.faultLine - 1] = fault.replace(LSP.faultFrom, LSP.faultTo);
  // The files are on disk under the addresses that the session names, as they are for an editor.
  const lsp = await inFolder({ 'tcp.tal': tcp, 'wrong.tal': wrong.join('\n') }, async (dir) => {
    const good = pathToFileURL(join(dir, 'tcp.tal')).href;
    const bad = pathToFileURL(join(dir, 'wrong.tal')).href;
    const s = session(bin, ['lsp'], dir, true);
    try {
      s.send({ id: 1, method: 'initialize', params: { processId: null, rootUri: null, capabilities: {} } });
      await s.wait((m) => m.id === 1, 20, 'answer to initialize');
      s.send({ method: 'initialized', params: {} });
      const open = (uri: string, text: string) =>
        s.send({
          method: 'textDocument/didOpen',
          params: { textDocument: { uri, languageId: 'talia', version: 1, text } },
        });
      open(bad, wrong.join('\n'));
      const published = await s.wait(
        (m) => m.method === 'textDocument/publishDiagnostics' && (m.params as { uri: string }).uri === bad,
        20,
        'diagnostics',
      );
      const all = (
        published.params as {
          diagnostics: { range: { start: { line: number; character: number } }; message: string }[];
        }
      ).diagnostics;
      if (all.length !== 1) throw new Error(`the changed tcp.tal has ${all.length} diagnostics, not 1`);
      open(good, tcp);
      // The server answers a hover after it has read the file: its diagnostics say that it has.
      await s.wait(
        (m) => m.method === 'textDocument/publishDiagnostics' && (m.params as { uri: string }).uri === good,
        20,
        'diagnostics of the file as it is',
      );
      const character = (lines[LSP.hoverLine - 1] as string).indexOf(LSP.hoverWord) + 1;
      s.send({
        id: 2,
        method: 'textDocument/hover',
        params: { textDocument: { uri: good }, position: { line: LSP.hoverLine - 1, character } },
      });
      const hover = (await s.wait((m) => m.id === 2, 20, 'answer to hover')).result as {
        contents: { value: string };
      } | null;
      const text = hover?.contents.value.replace(/^```talia\n/, '').replace(/\n```$/, '');
      if (!text) throw new Error(`talia lsp gave no hover text for ${LSP.hoverWord}`);
      const at = all[0].range.start;
      return {
        lines: wrong.slice(LSP.first - 1, LSP.last),
        first: LSP.first,
        changed: {
          line: LSP.faultLine,
          from: LSP.faultFrom.replace(/^=\s*/, ''),
          to: LSP.faultTo.replace(/^=\s*/, ''),
        },
        diagnostic: { line: at.line + 1, column: at.character + 1, message: all[0].message },
        hover: { line: LSP.hoverLine, word: LSP.hoverWord, text },
      };
    } finally {
      s.stop();
    }
  });

  // This example uses only a timeout. Omit the variable counts and witness.
  const request = { name: 'check', arguments: { property: [GOAL_NAME], timeout_seconds: MCP_SECONDS } };
  const mcp = await inFolder({ [HANDSHAKE_FILE]: handshake }, async (dir) => {
    // A port of its own, so a workbench of the developer on the default port is left alone.
    const port = 20000 + Math.floor(Math.random() * 20000);
    const s = session(bin, ['mcp', HANDSHAKE_FILE, '--port', `${port}`, '--memory-limit', '2048'], dir, false);
    try {
      s.send({
        id: 1,
        method: 'initialize',
        params: { protocolVersion: '2025-06-18', capabilities: {}, clientInfo: { name: 'record', version: '0' } },
      });
      await s.wait((m) => m.id === 1, 20, 'answer to initialize');
      s.send({ method: 'notifications/initialized' });
      s.send({ id: 2, method: 'tools/call', params: request });
      const answer = (await s.wait((m) => m.id === 2, MCP_SECONDS + 60, 'answer to check')).result as {
        isError?: boolean;
        content: { text: string }[];
      };
      if (answer.isError) throw new Error(`the MCP check failed: ${answer.content[0]?.text}`);
      const report = JSON.parse(answer.content[0].text) as {
        format: string;
        selection: unknown;
        jobs: {
          property: string;
          scenario: string;
          actual: string;
          expected: string;
          matched: boolean;
          reason: string;
          trace?: { steps: { action: { name: string; arguments: { value: unknown }[] } }[] };
        }[];
      };
      const job = report.jobs.find((j) => j.property === GOAL_NAME);
      if (!job?.trace) throw new Error(`the MCP check gave no trace for ${GOAL_NAME}`);
      if (job.actual !== 'Witness' || job.matched !== true || job.reason !== 'search stopped') {
        throw new Error(
          `MCP specimen changed unexpectedly: actual=${job.actual}, matched=${String(job.matched)}, reason=${job.reason}`,
        );
      }
      return {
        request: JSON.stringify(request, null, 1).split('\n'),
        response: JSON.stringify(
          {
            format: report.format,
            selection: report.selection,
            jobs: [
              {
                property: job.property,
                scenario: job.scenario,
                actual: job.actual,
                expected: job.expected,
                matched: job.matched,
                reason: job.reason,
              },
            ],
          },
          null,
          1,
        ).split('\n'),
      };
    } finally {
      s.stop();
    }
  });

  // compile: what it says, the action active_open in the module, and of one config its head and what the scenario sets.
  const compile = await inFolder({ 'tcp.tal': tcp }, (dir) => {
    const said = run(bin, dir, ['compile', 'tcp.tal', '--out', 'comp', '--module', 'tcp']).trim();
    const tla = readFileSync(join(dir, 'comp/tcp.tla'), 'utf8').split('\n');
    const start = tla.findIndex((l) => l.startsWith(TLA_ACTION));
    if (start < 0) throw new Error(`the compiled module has no ${TLA_ACTION}`);
    const cfgName = 'aptcp__inv.cfg';
    const cfg = readFileSync(join(dir, 'comp', cfgName), 'utf8').split('\n');
    return {
      command: 'talia compile tcp.tal --out comp --module tcp',
      said,
      tla: tla.slice(start, start + 9),
      tlaFirst: start + 1,
      cfgName,
      cfg: [cfg[0], '...', ...cfg.filter((l) => l.startsWith('CONSTANT v_') || l.startsWith('INVARIANT'))],
      files: readdirSync(join(dir, 'comp')).sort(),
    };
  });

  // init: what it says, with the folder's path cut to its name, and the two Talia files of a new project. The folder is
  // new and under the system's folder for temporary files, so it is in no Git repository on any machine: there
  // `talia init` also runs `git init` and writes .gitignore, which the specimen does not show.
  const init = await inFolder({}, (dir) => {
    const said = run(bin, dir, ['init', 'proj']).trim().replace(join(dir, 'proj'), 'proj');
    const file = (name: string) =>
      readFileSync(join(dir, 'proj', name), 'utf8')
        .trimEnd()
        .split('\n');
    return { command: 'talia init proj', said, toml: file('talia.toml'), model: file('model.tal') };
  });

  const data = {
    check: { command: `talia ${checkArgs.join(' ')}`, lines: checkOut.slice(from, to + 1) },
    lsp,
    mcp,
    compile,
    init,
  };
  return `${JSON.stringify(data, null, 1)}\n`;
}
