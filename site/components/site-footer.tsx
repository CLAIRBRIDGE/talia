import Link from 'next/link';
import { GITHUB_URL } from '@/components/site-nav';
import { Wordmark } from '@/components/wordmark';
import { DISCORD_URL } from '@/lib/shared';

/* The wordmark, then the links in three small labelled columns. The licences and the citation live in the public
   repo; the typefaces and their licences are named in site/README.md. */

type Item = { label: string; href?: string };

const LICENCE_LINK = 't-nav-link inline-flex min-h-8 items-center pointer-coarse:min-h-11';

const COLUMNS: { title: string; items: Item[] }[] = [
  {
    title: 'Learn',
    items: [
      { label: 'Your first model', href: '/docs/learn/tutorial' },
      { label: 'Set up your agent', href: '/docs/learn/set-up-your-agent' },
      { label: 'Documentation', href: '/docs/learn/why-talia' },
    ],
  },
  {
    title: 'Project',
    items: [
      { label: 'GitHub', href: GITHUB_URL },
      { label: 'Cite Talia', href: `${GITHUB_URL}/blob/main/CITATION.cff` },
    ],
  },
  // The @CLAIRBRIDGE handle on X and the Discord invite.
  {
    title: 'Social',
    items: [
      { label: 'X', href: 'https://x.com/CLAIRBRIDGE' },
      { label: 'Discord', href: DISCORD_URL },
    ],
  },
];

/** `width`: the width and side padding of the page above it, so that the footer has the same edges. */
export function SiteFooter({ width = 'max-w-[1260px] px-4 sm:px-6' }: { width?: string }) {
  return (
    <footer>
      <div className={`mx-auto grid gap-x-12 gap-y-10 pt-6 pb-16 lg:grid-cols-[minmax(0,1fr)_auto] ${width}`}>
        {/* The wordmark at the top, and the maker and the legal line in the bottom corner. */}
        <div className="flex flex-col items-start justify-between gap-y-8">
          <Link href="/" className="-mx-1 inline-block rounded-sm px-1 py-2 text-(--ink-2)" aria-label="Talia home">
            <Wordmark aria-hidden className="h-[20px] w-auto" />
          </Link>
          <div>
            <Maker />
            <Legal className="mt-2" />
          </div>
        </div>

        <div>
          <nav
            aria-label="Footer"
            className="grid grid-cols-2 gap-x-6 gap-y-6 text-[14px] min-[420px]:grid-cols-3 md:gap-x-12"
          >
            {COLUMNS.map((c) => (
              <div key={c.title}>
                <h2 className="pb-1 text-[12px] text-(--muted)">{c.title}</h2>
                <ul>
                  {c.items.map((item) => (
                    <li key={item.label}>
                      <Entry {...item} />
                    </li>
                  ))}
                </ul>
              </div>
            ))}
          </nav>
        </div>
      </div>
    </footer>
  );
}

function Entry({ label, href }: Item) {
  // 44px rows and touch target width for a finger; tighter for a mouse.
  const cls =
    'inline-flex min-h-8 items-center whitespace-normal min-[420px]:whitespace-nowrap pointer-coarse:min-h-11 pointer-coarse:min-w-11';
  if (!href) return <span className="inline-flex min-h-8 items-center py-1.5 text-(--muted)">{label}</span>;
  return href.startsWith('/') ? (
    <Link href={href} className={`t-nav-link ${cls}`}>
      {label}
    </Link>
  ) : (
    <a href={href} className={`t-nav-link ${cls}`}>
      {label}
    </a>
  );
}

export function MakerMark() {
  return (
    <a
      href="https://clairbridge.tech"
      className="-mx-1 inline-flex min-h-8 items-center rounded-sm px-1 pointer-coarse:min-h-11"
    >
      <span className="sr-only">CLAIRBRIDGE</span>
      <span aria-hidden className="t-clairbridge inline-block h-[20px] w-[106px]" />
    </a>
  );
}

/** The maker's credit. The logo is public/brand/clairbridge-logo.svg, served by the site itself (.t-clairbridge in
    global.css), used as a stencil and filled with one CLAIRBRIDGE colour; its BRIDGE letters are cut out, so the
    page shows through. */
function Maker({ className = '' }: { className?: string }) {
  return (
    <p className={`flex items-center gap-2.5 font-serif text-[15px] text-(--ink-2) italic ${className}`}>
      A project by
      {/* The logo links to the maker's site. */}
      <MakerMark />
    </p>
  );
}

/** The privacy notice, the licences and the copyright. The licence leads the copyright; no separator, just space.
    Talia is dual licensed: each name links to its own file in the public repo. */
function Legal({ className = '' }: { className?: string }) {
  return (
    <p className={`flex flex-wrap items-center gap-x-4 text-[13px] text-(--muted) ${className}`}>
      {/* The privacy notice (app/(home)/privacy): no logs, no cookies, no analytics. */}
      <Link href="/privacy" className={LICENCE_LINK}>
        Privacy
      </Link>
      <span>
        <a href={`${GITHUB_URL}/blob/main/LICENSE-MIT`} className={LICENCE_LINK}>
          MIT
        </a>{' '}
        or{' '}
        <a href={`${GITHUB_URL}/blob/main/LICENSE-APACHE`} className={LICENCE_LINK}>
          Apache-2.0
        </a>
      </span>
      <span>© 2026 CLAIRBRIDGE</span>
    </p>
  );
}

/** The footer of a docs page, alone under the previous and next links: the maker's credit on the left and the
    copyright on the right, on one baseline. The homepage and privacy page use the full footer: the credit under the
    wordmark, and the copyright line under the links. */
export function SiteFooterLine({ className = '' }: { className?: string }) {
  return (
    <div className={`flex flex-col gap-3 sm:flex-row sm:items-center sm:justify-between ${className}`}>
      <Maker />
      <Legal />
    </div>
  );
}
