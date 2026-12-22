/* Colours Talia code the way the docs do. The page shows fragments of a model, so this reads the words and needs no
   complete file. The words come from the docs' grammar, and the colours from their code theme. */

const KEYWORDS = new Set(
  (
    'spec scenario fn derived inst env action update type state const param init step assume invariant reach temporal ' +
    'use pub symmetric refines next if else when require requires decreases assert choose case let for fair in notin ' +
    'union intersect subseteq any all always eventually enabled pick'
  ).split(' '),
);

const TOKEN =
  /#.*$|"(?:\\.|[^"\\])*"?|[A-Za-z_][A-Za-z0-9_]*'?|\d+|<=>|=>|&&|\|\||\|->|->|\.\.|\?\?|\/\/|==|!=|<=|>=|[=+\-*/%|:?!<>]/g;

function kindOf(token: string, next: string, parameters: string[]): string {
  const first = token[0] as string;
  if (first === '#') return 'comment';
  if (first === '"') return 'string';
  if (/\d/.test(first) || token === 'True' || token === 'False') return 'literal';
  if (!/[A-Za-z_]/.test(first)) return 'op';
  if (token.endsWith("'")) return 'primed';
  if (KEYWORDS.has(token)) return 'kw';
  if (/[A-Z]/.test(first)) return 'type';
  if (parameters.includes(token)) return 'param';
  return next === '(' ? 'call' : 'name';
}

/** `parameters` are the names bound by the action around this code. */
export function TaliaCode({ text, parameters = [] }: { text: string; parameters?: string[] }) {
  const parts = [];
  let at = 0;
  for (const match of text.matchAll(TOKEN)) {
    const token = match[0];
    const start = match.index;
    if (start > at) parts.push(text.slice(at, start));
    const kind = kindOf(token, text[start + token.length] ?? '', parameters);
    parts.push(
      <span key={start} className={`tok-${kind}`}>
        {token}
      </span>,
    );
    at = start + token.length;
  }
  if (at < text.length) parts.push(text.slice(at));
  return <span className="talia-code">{parts}</span>;
}
