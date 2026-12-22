import type { Link, Parent, Root } from 'mdast';
import { GITHUB_URL } from './shared';

/* The docs link to repo files outside docs/ with relative paths, such as `../../src/serve/PROTOCOL.md` from
   docs/reference. Those paths work on GitHub but not here, where only selected docs folders are pages, so
   they become links to the file in the public repo. Every docs page is two folders below the repo root, so
   `../../` is the root. Links between docs pages (`cli.md`, `../learn/fairness.mdx`) are left for fumadocs. */
const OUT_OF_DOCS = /^\.\.\/\.\.\/(.+)$/;

function visit(node: Parent) {
  for (const child of node.children) {
    if (child.type === 'link') {
      const match = OUT_OF_DOCS.exec((child as Link).url);
      if (match) (child as Link).url = `${GITHUB_URL}/blob/main/${match[1]}`;
    }
    if ('children' in child) visit(child as Parent);
  }
}

export function remarkRepoLinks() {
  return (tree: Root) => visit(tree);
}
