import type { Heading, Root } from 'mdast';

/** The text of the first `# ` heading, or the file name when there is none. */
export function titleFromHeading(source: string, path: string): string {
  const match = /^#\s+(.+?)\s*#*\s*$/m.exec(source);
  if (match) return match[1].replace(/[`*_]/g, '');
  const name = path.split('/').pop() ?? path;
  return name.replace(/\.mdx?$/, '').replace(/[-_]/g, ' ');
}

/** Drops the first depth-1 heading: the docs layout already shows it as the page title. */
export function remarkTitleFromHeading() {
  return (tree: Root) => {
    const index = tree.children.findIndex((node) => node.type === 'heading' && (node as Heading).depth === 1);
    if (index !== -1) tree.children.splice(index, 1);
  };
}
