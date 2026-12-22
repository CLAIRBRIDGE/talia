import path from 'node:path';
import defaultMdxComponents from 'fumadocs-ui/mdx';
import type { ComponentProps } from 'react';
import { SamePageAnchor } from '@/components/docs/doc-link';
import { source } from './source';

type Page = ReturnType<typeof source.getPages>[number];

/** Turns the docs' own relative Markdown links (`grammar.md#reserved-words`) into site URLs. Links to repository
 *  files outside docs/ (the Pest grammar, examples) have no page on the site, so they render as plain text. */
export function docLink(page: Page) {
  const pages = source.getPages();
  const A = defaultMdxComponents.a;
  // biome-ignore lint/correctness/noComponentHookFactories: a stateless server component made once per page, like Fumadocs' createRelativeLink
  return function DocLink({ href, ...props }: ComponentProps<'a'>) {
    if (href?.startsWith('#')) {
      return <SamePageAnchor href={href} {...props} />;
    }
    if (!href || /^[a-z]+:/i.test(href) || href.startsWith('/')) {
      return <A href={href} {...props} />;
    }
    const [file, hash] = href.split('#');
    const target = path.posix.normalize(path.posix.join(path.posix.dirname(page.path), file));
    const match = pages.find((p) => p.path === target);
    if (match) return <A href={hash ? `${match.url}#${hash}` : match.url} {...props} />;
    return <span>{props.children}</span>;
  };
}
