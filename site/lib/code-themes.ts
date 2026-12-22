// Code colours for the docs. The colours themselves live in app/tokens.css (--code-* and the inks), so light and
// dark come from the page's theme, not from Shiki. Shiki's theme parser only accepts hex, so each role gets a
// placeholder hex that `colorReplacements` swaps for its CSS variable in the output.
const ROLES = {
  ink: 'var(--ink)',
  ink2: 'var(--ink-2)',
  muted: 'var(--muted)',
  surface: 'var(--surface)',
  keyword: 'var(--code-keyword)',
  type: 'var(--code-type)',
  literal: 'var(--code-literal)',
  string: 'var(--code-string)',
  primed: 'var(--code-primed)',
  operator: 'var(--code-operator)',
  call: 'var(--code-call)',
  holds: 'var(--holds)',
  violation: 'var(--violation)',
  warn: 'var(--mark-ink)',
};
type Role = keyof typeof ROLES;

const placeholder = Object.fromEntries(
  Object.keys(ROLES).map((role, i) => [role, `#0000${(i + 1).toString(16).padStart(2, '0')}`]),
) as Record<Role, string>;

const c = placeholder;

function theme(name: string, type: 'light' | 'dark') {
  return {
    name,
    type,
    colors: { 'editor.foreground': c.ink, 'editor.background': c.surface },
    colorReplacements: Object.fromEntries(Object.entries(ROLES).map(([role, css]) => [placeholder[role as Role], css])),
    tokenColors: [
      { settings: { foreground: c.ink } },
      { scope: ['comment', 'punctuation.definition.comment'], settings: { foreground: c.muted, fontStyle: 'italic' } },
      { scope: ['keyword', 'storage', 'keyword.declaration'], settings: { foreground: c.keyword, fontStyle: 'bold' } },
      { scope: ['keyword.operator'], settings: { foreground: c.ink2, fontStyle: '' } },
      { scope: ['keyword.operator.logical'], settings: { foreground: c.operator } },
      { scope: ['keyword.operator.word'], settings: { foreground: c.keyword, fontStyle: 'bold' } },
      { scope: ['string', 'constant.character'], settings: { foreground: c.string } },
      { scope: ['constant.numeric', 'constant.language'], settings: { foreground: c.literal } },
      { scope: ['entity.name.type', 'support.type'], settings: { foreground: c.type } },
      { scope: ['entity.name.function', 'support.function'], settings: { foreground: c.ink } },
      { scope: ['entity.name.function.call'], settings: { foreground: c.call } },
      { scope: ['variable.parameter', 'variable.other'], settings: { foreground: c.ink } },
      { scope: ['variable.other.primed', 'keyword.operator.prime'], settings: { foreground: c.primed } },
      { scope: ['markup.inserted.talia-report'], settings: { foreground: c.holds, fontStyle: 'bold' } },
      { scope: ['markup.deleted.talia-report'], settings: { foreground: c.violation, fontStyle: 'bold' } },
      { scope: ['markup.warning.talia-report'], settings: { foreground: c.warn, fontStyle: 'bold' } },
    ],
  };
}

// Both are the same theme: the CSS variables already switch with the page.
export const codeLight = theme('talia-light', 'light');
export const codeDark = theme('talia-dark', 'dark');
