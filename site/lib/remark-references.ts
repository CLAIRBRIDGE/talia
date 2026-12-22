import type { Root, RootContent } from 'mdast';

/* A page with a section "References" is cut in two at that heading: the text goes into <DocText> and the section, to
   the end of the page, into <DocReferences>. The docs page renders the two apart (app/docs/[[...slug]]/page.tsx), so
   the references stand under the links to the previous and the next page. A page without that section is wholly
   <DocText>.
   The Markdown file keeps its references at its end, where a reader of the plain file expects them. */

export const REFERENCES_HEADING = 'References';

const textOf = (node: RootContent): string =>
  'value' in node ? node.value : 'children' in node ? (node.children as RootContent[]).map(textOf).join('') : '';
const wrap = (name: string, children: RootContent[]) =>
  ({ type: 'mdxJsxFlowElement', name, attributes: [], children }) as unknown as RootContent;

export function remarkReferences() {
  return (tree: Root) => {
    const at = tree.children.findIndex(
      (node) => node.type === 'heading' && node.depth === 2 && textOf(node).trim() === REFERENCES_HEADING,
    );
    // Imports and exports of an .mdx page stay at the top level.
    const top = tree.children.filter((node) => (node.type as string) === 'mdxjsEsm');
    const rest = tree.children.filter((node) => (node.type as string) !== 'mdxjsEsm');
    const cut = at < 0 ? rest.length : rest.indexOf(tree.children[at]);
    // Every page is wrapped, also one without references: a rendering that shows only <DocReferences> then shows
    // nothing of such a page, whatever the caller forgets.
    tree.children = [
      ...top,
      wrap('DocText', rest.slice(0, cut)),
      ...(cut < rest.length ? [wrap('DocReferences', rest.slice(cut))] : []),
    ];
  };
}
