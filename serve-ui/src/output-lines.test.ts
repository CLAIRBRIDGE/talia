import { describe, expect, test } from 'bun:test';
import { type OutputKind, type OutputSpan, tokenizeOutputLines } from './output-lines';

const ANSI_TO_KIND: Record<string, OutputKind> = {
  '1;31': 'bad-bold',
  '31': 'bad',
  '32': 'ok',
  '33': 'info',
  '1': 'bold',
  '2': 'dim',
};

/** Parses ANSI SGR spans produced by `Report::human_colored(true)` into normalized `OutputSpan[]`. */
function parseAnsiLine(line: string): OutputSpan[] {
  const out: OutputSpan[] = [];
  let kind: OutputKind = 'plain';
  let pos = 0;
  // biome-ignore lint/suspicious/noControlCharactersInRegex: parsing ANSI SGR escape sequences from recorded fixture
  const re = /\x1b\[([0-9;]*)m/g;
  for (const m of line.matchAll(re)) {
    const idx = m.index ?? 0;
    if (idx > pos) out.push({ text: line.slice(pos, idx), kind });
    const code = m[1] ?? '';
    kind = code === '0' || code === '' ? 'plain' : (ANSI_TO_KIND[code] ?? 'plain');
    pos = idx + m[0].length;
  }
  if (pos < line.length) out.push({ text: line.slice(pos), kind });
  return mergeAdjacent(out);
}

function mergeAdjacent(spans: OutputSpan[]): OutputSpan[] {
  const merged: OutputSpan[] = [];
  for (const s of spans) {
    if (!s.text) continue;
    const prev = merged[merged.length - 1];
    if (prev && prev.kind === s.kind) prev.text += s.text;
    else merged.push({ ...s });
  }
  return merged;
}

/** Normalizes leading whitespace inside a dim span so `"  \x1b[2mtext\x1b[0m"` and `"\x1b[2m  text\x1b[0m"` compare equal. */
function normalizeLeadingSpace(spans: OutputSpan[]): OutputSpan[] {
  const out: OutputSpan[] = [];
  for (const s of spans) {
    const m = s.kind === 'dim' ? s.text.match(/^(\s+)(.+)$/) : null;
    if (m) {
      out.push({ text: m[1] as string, kind: 'plain' }, { text: m[2] as string, kind: 'dim' });
    } else {
      out.push(s);
    }
  }
  return mergeAdjacent(out);
}

async function assertAnsiParity(baseName: string) {
  const plainText = await Bun.file(
    `${import.meta.dir}/../../src/trace/tests/fixtures/${baseName}.txt`,
  ).text();
  const ansiText = await Bun.file(
    `${import.meta.dir}/../../src/trace/tests/fixtures/${baseName}.ansi`,
  ).text();
  const expectedLines = ansiText
    .trimEnd()
    .split('\n')
    .map((l) => normalizeLeadingSpace(parseAnsiLine(l)));
  const actualLines = tokenizeOutputLines(plainText).map(normalizeLeadingSpace);

  expect(actualLines.length).toBe(expectedLines.length);
  for (let i = 0; i < expectedLines.length; i++) {
    expect(actualLines[i]).toEqual(expectedLines[i]);
  }
}

describe('tokenizeOutputLines — 1:1 parity against recorded Rust ANSI fixtures', () => {
  test('matches every line and span of colours-report.ansi verbatim', async () => {
    await assertAnsiParity('colours-report');
  });

  test('matches every line and span of colours-extra.ansi (mid-line file:line:col, no-fingerprints plain clause, replay line, engine FingerprintReference note)', async () => {
    await assertAnsiParity('colours-extra');
    const plainText = await Bun.file(
      `${import.meta.dir}/../../src/trace/tests/fixtures/colours-extra.txt`,
    ).text();
    const lines = plainText.trimEnd().split('\n');
    const tokenized = tokenizeOutputLines(plainText);
    const noFpIdx = lines.findIndex((l) => l.startsWith('full states, no fingerprints:'));
    expect(noFpIdx).toBeGreaterThan(-1);
    expect(tokenized[noFpIdx]).toEqual([{ text: lines[noFpIdx] as string, kind: 'plain' }]);
    expect(tokenized[noFpIdx + 1]).toEqual([{ text: lines[noFpIdx + 1] as string, kind: 'plain' }]);
  });
});
