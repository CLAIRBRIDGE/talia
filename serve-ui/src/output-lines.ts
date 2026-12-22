export type OutputKind = 'plain' | 'ok' | 'bad' | 'bad-bold' | 'info' | 'bold' | 'dim';

export type OutputSpan = { text: string; kind: OutputKind };

// Matches `(file.tal:12)`, `(file.tal:12:5)`, or bare `file.tal:12` / `file.tal:12:5` embedded mid-line.
const INLINE_PLACE = /(\([\w./-]+:\d+(?::\d+)?\)|\b[\w./-]+\.tal:\d+(?::\d+)?\b)/g;

const REPLAY_PREFIX =
  /^\s*(?:help:|note:|fits |trace replayed:|lasso replayed:|trace not replayed:|trace (?:path replayed; )?not checked:|lasso (?:path replayed; )?not checked:|With `allow Deadlock`|If this stop is correct)/;

function withInlinePlaces(text: string, base: OutputKind = 'plain'): OutputSpan[] {
  if (!text) return [];
  const parts = text.split(INLINE_PLACE);
  const out: OutputSpan[] = [];
  for (let i = 0; i < parts.length; i++) {
    const part = parts[i];
    if (!part) continue;
    out.push({ text: part, kind: i % 2 === 1 ? 'dim' : base });
  }
  return out;
}

/**
 * Tokenizes one line of `talia check` human report text to match the ANSI spans in
 * `src/trace/report_style.rs`, `report_results.rs`, `report_details.rs`, `report_human.rs`,
 * `replay_mark.rs`, `value.rs`, and `diagnosis.rs`.
 */
export function tokenizeOutputLine(text: string, inCollisionNote = false): OutputSpan[] {
  // Multi-line fingerprint collision explanation: every non-empty continuation line is dimmed by `paint.dim`,
  // whether indented (first line of meaning) or unindented (subsequent lines of meaning).
  if (inCollisionNote && text.trim().length > 0) {
    return [{ text, kind: 'dim' }];
  }

  // Trailing aligned file:line[:col] or parenthesized (file:line[:col]) at end of line.
  const place = text.match(/^(.*?)(\s+)(\(?[\w./-]+:\d+(?::\d+)?\)?)$/);
  const body = place ? (place[1] as string) : text;
  const tail: OutputSpan[] = place
    ? [
        { text: place[2] as string, kind: 'plain' },
        { text: place[3] as string, kind: 'dim' },
      ]
    : [];

  const spans: OutputSpan[] = [];

  // 1. Verdict lines: ✓ / ✗ / •
  const verdict = body.match(/^([✓✗•]) (.*)$/);
  if (verdict) {
    const sym = verdict[1] as string;
    const rest = verdict[2] as string;
    const symKind: OutputKind = sym === '✗' ? 'bad-bold' : sym === '✓' ? 'ok' : 'info';

    if (sym === '✗' && rest.startsWith('deadlock:')) {
      spans.push(
        { text: '✗ deadlock:', kind: 'bad-bold' },
        ...withInlinePlaces(rest.slice('deadlock:'.length)),
      );
      return [...spans, ...tail];
    }
    if (sym === '•' && rest.startsWith('deadlock:')) {
      spans.push({ text: '•', kind: 'info' }, ...withInlinePlaces(` ${rest}`));
      return [...spans, ...tail];
    }

    // `name: expected X, got Y` (with optional trailing `, and ...` / `(conditional ...)`)
    const expectedGot = rest.match(/^([^:]+)(: expected [^,]+, got )([^,(]+)(.*)$/);
    if (expectedGot) {
      spans.push(
        { text: sym, kind: symKind },
        { text: ' ', kind: 'plain' },
        { text: expectedGot[1] as string, kind: 'bold' },
        { text: expectedGot[2] as string, kind: 'plain' },
        { text: (expectedGot[3] as string).trimEnd(), kind: 'bad' },
      );
      const trailingSpace = (expectedGot[3] as string).slice((expectedGot[3] as string).trimEnd().length);
      const after = `${trailingSpace}${expectedGot[4]}`;
      if (after) spans.push(...withInlinePlaces(after));
      return [...spans, ...tail];
    }

    // `name: expected X, found none to length N`
    const foundNone = rest.match(/^([^:]+)(: expected [^,]+, )(found none[^,]*)(.*)$/);
    if (foundNone) {
      spans.push(
        { text: sym, kind: symKind },
        { text: ' ', kind: 'plain' },
        { text: foundNone[1] as string, kind: 'bold' },
        { text: foundNone[2] as string, kind: 'plain' },
        { text: foundNone[3] as string, kind: 'bad' },
        ...withInlinePlaces(foundNone[4] as string),
      );
      return [...spans, ...tail];
    }

    // `name: expected X; Z3 does not check deadlocks`
    const z3Deadlock = rest.match(/^([^:]+)(: expected [^;]+; )(Z3 does not check deadlocks)(.*)$/);
    if (z3Deadlock) {
      spans.push(
        { text: sym, kind: symKind },
        { text: ' ', kind: 'plain' },
        { text: z3Deadlock[1] as string, kind: 'bold' },
        { text: z3Deadlock[2] as string, kind: 'plain' },
        { text: z3Deadlock[3] as string, kind: 'bad' },
        ...withInlinePlaces(z3Deadlock[4] as string),
      );
      return [...spans, ...tail];
    }

    // Colon-separated: `name: detail`
    const colon = rest.match(/^([^:]+)(: .*)$/);
    if (colon) {
      spans.push(
        { text: sym, kind: symKind },
        { text: ' ', kind: 'plain' },
        { text: colon[1] as string, kind: 'bold' },
        ...withInlinePlaces(colon[2] as string),
      );
      return [...spans, ...tail];
    }

    // Verb form: `name holds` / `name is reachable` / etc.
    const verb = rest.match(
      /^(.+?)( (?:holds?|is reachable|is unreachable|has a counterexample|reaches a deadlock|stopped).*)$/,
    );
    if (verb) {
      spans.push(
        { text: sym, kind: symKind },
        { text: ' ', kind: 'plain' },
        { text: verb[1] as string, kind: 'bold' },
        ...withInlinePlaces(verb[2] as string),
      );
      return [...spans, ...tail];
    }

    spans.push({ text: sym, kind: symKind }, { text: ' ', kind: 'plain' }, ...withInlinePlaces(rest));
    return [...spans, ...tail];
  }

  // 2. Lasso end: `  ↺ loops to step N` / `  ↺ stutters forever ...`
  const lasso = body.match(/^(\s*)(↺ .+)$/);
  if (lasso) {
    return [{ text: lasso[1] as string, kind: 'plain' }, { text: lasso[2] as string, kind: 'bad' }, ...tail];
  }

  // 3. Warning / diagnosis prefixes
  const infoPrefix = body.match(/^(\s*)(warning:|diagnosis:)(.*)$/);
  if (infoPrefix) {
    return [
      ...(infoPrefix[1] ? [{ text: infoPrefix[1], kind: 'plain' as const }] : []),
      { text: infoPrefix[2] as string, kind: 'info' as const },
      ...withInlinePlaces(infoPrefix[3] as string),
      ...tail,
    ];
  }

  // 4. Dim guidance / help / replay mark / notes / fits
  if (REPLAY_PREFIX.test(body)) {
    return [{ text: body, kind: 'dim' }, ...tail];
  }

  // 5. Fairness dependency: `  holds only because of <clause> (<meaning>),`
  const dep = body.match(/^(\s*)(holds only because of)( )([^,(]+?)(\s*\([^)]+\))?(,?\s*)$/);
  if (dep) {
    spans.push(
      { text: dep[1] as string, kind: 'plain' },
      { text: dep[2] as string, kind: 'ok' },
      { text: dep[3] as string, kind: 'plain' },
      { text: dep[4] as string, kind: 'bold' },
    );
    if (dep[5]) spans.push({ text: dep[5], kind: 'dim' });
    if (dep[6]) spans.push({ text: dep[6], kind: 'plain' });
    return [...spans, ...tail];
  }

  // 6. Trace step header: `  0 init` / `  1 passive_open(A, B) [branch]`
  const stepHead = body.match(/^(\s{2})(\d+ )(.+?)(\s+\[[^\]]+\])?$/);
  if (stepHead) {
    const call = stepHead[3] as string;
    spans.push({ text: stepHead[1] as string, kind: 'plain' });
    if (call === '(action not known)') {
      spans.push({ text: stepHead[2] as string, kind: 'bold' }, { text: call, kind: 'dim' });
    } else {
      spans.push({ text: `${stepHead[2]}${call}`, kind: 'bold' });
    }
    if (stepHead[4]) spans.push({ text: stepHead[4], kind: 'plain' });
    return [...spans, ...tail];
  }

  // 7. State change value after FIRST ` → `, stopping before optional `  via ...`
  const arrowIdx = body.indexOf(' → ');
  if (body.startsWith('     ') && arrowIdx > 5) {
    const prefix = body.slice(0, arrowIdx + 3);
    const rest = body.slice(arrowIdx + 3);
    const viaIdx = rest.indexOf('  via ');
    if (viaIdx >= 0) {
      return [
        { text: prefix, kind: 'plain' },
        { text: rest.slice(0, viaIdx), kind: 'bold' },
        { text: rest.slice(viaIdx), kind: 'plain' },
        ...tail,
      ];
    }
    return [{ text: prefix, kind: 'plain' }, { text: rest, kind: 'bold' }, ...tail];
  }

  return [...withInlinePlaces(body), ...tail];
}

/** Tokenizes a full multi-line report, tracking multi-line fingerprint collision notes from `FingerprintReference::warning`. */
export function tokenizeOutputLines(text: string): OutputSpan[][] {
  const lines = text.trimEnd().split('\n');
  let inCollisionNote = false;
  return lines.map((line) => {
    const isNewRecord =
      line === '' || /^[✓✗•] /.test(line) || /^warning:/.test(line) || /^[\w./-]+\.tal, spec /.test(line);
    const isCollisionHead = line.startsWith('fingerprint mode: ');
    if (isCollisionHead) {
      inCollisionNote = true;
      return tokenizeOutputLine(line, false);
    }
    if (isNewRecord) {
      inCollisionNote = false;
    }
    const spans = tokenizeOutputLine(line, inCollisionNote);
    if (inCollisionNote && line.endsWith('--exact compares full states')) {
      inCollisionNote = false;
    }
    return spans;
  });
}
