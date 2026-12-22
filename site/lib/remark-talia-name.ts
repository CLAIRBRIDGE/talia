import type { ElementContent } from 'hast';
import type { Parent, Root, RootContent, Text } from 'mdast';

/* Sets every "Talia" in the docs prose as the styled name, the same markup as <TaliaName /> (components/talia-name.tsx)
   and the same .t-name CSS, as the homepage does. Each name stays an mdast text node "Talia" that renders as the styled
   span (the hName and hChildren fields of its data), so the Markdown output (llms.txt, Copy Markdown, search) still says plain "Talia".
   The docs are plain .md, which cannot reference a React component. Code, inline code and the lowercase command
   `talia` are left alone. */
const NAME = /\bTalia\b/g;
const SKIP = new Set(['code', 'inlineCode', 'html']);

const letter = (cls: string, ch: string): ElementContent => ({
  type: 'element',
  tagName: 'span',
  properties: { className: [cls] },
  children: [
    {
      type: 'element',
      tagName: 'span',
      properties: { className: ['t-name-src'] },
      children: [{ type: 'text', value: ch }],
    },
  ],
});

function nameNode(): Text {
  return {
    type: 'text',
    value: 'Talia',
    data: {
      hName: 'span',
      hProperties: { className: ['t-name'] },
      hChildren: [
        { type: 'text', value: 'T' },
        letter('t-name-a', 'a'),
        letter('t-name-l', 'l'),
        letter('t-name-i', 'i'),
        letter('t-name-end', 'a'),
      ],
    },
  };
}

function visit(parent: Parent) {
  const out: RootContent[] = [];
  for (const child of parent.children as RootContent[]) {
    if (child.type === 'text' && !child.data && NAME.test(child.value)) {
      NAME.lastIndex = 0;
      child.value.split(NAME).forEach((part, i) => {
        if (i > 0) out.push(nameNode());
        if (part) out.push({ type: 'text', value: part });
      });
      continue;
    }
    NAME.lastIndex = 0;
    if (!SKIP.has(child.type) && 'children' in child) visit(child as Parent);
    out.push(child);
  }
  parent.children = out as Parent['children'];
}

export function remarkTaliaName() {
  return (tree: Root) => visit(tree);
}
