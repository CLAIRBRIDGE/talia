import type { Root, RootContent } from 'mdast';

/* Replaces HTML comment placeholders `<!-- figure:ComponentName -->` in plain `.md` docs with JSX figure elements
   during site compilation. That lets `.md` files whose paths are pinned by Rust tests (such as reference/language.md)
   embed monograph diagrams on the site while staying valid, clean Markdown on GitHub and in llms.txt. */

const FIGURE_COMMENT = /^<!--\s*figure:([A-Z][A-Za-z0-9]*)\s*-->$/;

export function remarkFigures() {
  return (tree: Root) => {
    tree.children = tree.children.map((node): RootContent => {
      if (node.type !== 'html') return node;
      const match = FIGURE_COMMENT.exec(node.value.trim());
      if (!match) return node;
      return {
        type: 'mdxJsxFlowElement',
        name: match[1],
        attributes: [],
        children: [],
      } as unknown as RootContent;
    });
  };
}
