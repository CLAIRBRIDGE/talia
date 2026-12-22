import { DocsBody, DocsDescription, DocsPage, DocsTitle, ViewOptionsPopover } from 'fumadocs-ui/layouts/docs/page';
import type { Metadata } from 'next';
import { notFound } from 'next/navigation';
import type { ReactNode } from 'react';
import { MarkdownCopyButton } from '@/components/docs/markdown-copy-button';
import { RulerToc, RulerTocPopover } from '@/components/docs/ruler-toc';
import { getMDXComponents } from '@/components/mdx';
import { SiteFooterLine } from '@/components/site-footer';
import { withTaliaName } from '@/components/talia-name';
import { docLink } from '@/lib/doc-links';
import { getPageImageUrl, getPageMarkdownUrl } from '@/lib/shared';
import { source } from '@/lib/source';

/* The references of a page (its section "References", to the end of the text) stand under the links to the previous
   and the next page: a reader at the end of the text meets the way on first, and the list of sources after it.
   lib/remark-references.ts cuts such a page into <DocText> and <DocReferences>; the page's text is rendered two
   times, and each time one of the two is shown. A page without that section is wholly <DocText> and is rendered one time. */
/** The address of a page's own section on where to go next. */
const WAY_ON = '#where-to-go-next';
/** The address of a page's references. */
const REFERENCES_AT = '#references';
const Shown = ({ children }: { children?: ReactNode }) => children;
const Hidden = () => null;
const TEXT = { DocText: Shown, DocReferences: Hidden };
const REFERENCES = { DocText: Hidden, DocReferences: Shown };

export default async function Page(props: PageProps<'/docs/[[...slug]]'>) {
  const params = await props.params;
  const page = source.getPage(params.slug);
  if (!page) notFound();

  const MDX = page.data.body;
  const markdownUrl = getPageMarkdownUrl(page).url;
  // A page whose text has a section "Where to go next" says the way on itself, for each kind of reader.
  const ownWayOn = page.data.toc.some((item) => item.url === WAY_ON);
  // Only a page with a section "References" has a second part. Without this test the second rendering of a page
  // that is not cut would show its whole text again (scripts/check-docs-once.ts fails on that).
  const references = page.data.toc.some((item) => item.url === REFERENCES_AT);

  return (
    <DocsPage
      toc={page.data.toc}
      full={page.data.full}
      // The page actions share the breadcrumb's row, at its right end, so the title has the full
      // width and no rule or row of its own for the buttons.
      // Under the previous and next links, the site footer's last line alone (credit, privacy, licence, copyright):
      // the full footer's link columns would repeat the sidebar and the nav.
      footer={{
        // No cards for the previous and the next page where the text ends with its own list of where to go.
        items: ownWayOn ? {} : undefined,
        children: (
          <>
            {/* Without the cards, their empty row still takes room: the margin gives the references the distance that
                two sections of the text have. */}
            {references && (
              <DocsBody className={ownWayOn ? '-mt-10' : 'mt-12'}>
                <MDX components={getMDXComponents({ a: docLink(page), ...REFERENCES })} />
              </DocsBody>
            )}
            <SiteFooterLine className="t-docs-footer-line mt-16" />
          </>
        ),
      }}
      breadcrumb={{
        component: (
          <div key="breadcrumb" className="flex min-h-8 items-center justify-end gap-4">
            <div className="t-doc-actions ms-auto flex shrink-0 items-center gap-2">
              <MarkdownCopyButton markdownUrl={markdownUrl} />
              <ViewOptionsPopover markdownUrl={markdownUrl} />
            </div>
          </div>
        ),
      }}
      tableOfContent={{ component: <RulerToc key="toc" title={page.data.title} /> }}
      tableOfContentPopover={{ component: <RulerTocPopover key="toc-popover" title={page.data.title} /> }}
    >
      <DocsTitle className="font-serif font-semibold">{withTaliaName(page.data.title)}</DocsTitle>
      <DocsDescription className="mb-0">{page.data.description}</DocsDescription>
      <DocsBody>
        <MDX components={getMDXComponents({ a: docLink(page), ...TEXT })} />
      </DocsBody>
    </DocsPage>
  );
}

export async function generateStaticParams() {
  return source.generateParams();
}

export async function generateMetadata(props: PageProps<'/docs/[[...slug]]'>): Promise<Metadata> {
  const params = await props.params;
  const page = source.getPage(params.slug);
  if (!page) notFound();

  return {
    title: page.data.title,
    description: page.data.description,
    openGraph: {
      images: getPageImageUrl(page).url,
    },
  };
}
