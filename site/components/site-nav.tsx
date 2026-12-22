import { FullSearchTrigger } from 'fumadocs-ui/layouts/shared/slots/search-trigger';
import Link from 'next/link';
import { DiscordIcon } from '@/components/icons/discord';
import { GithubIcon } from '@/components/icons/github';
import { ThemeToggle } from '@/components/theme-toggle';
import { Wordmark } from '@/components/wordmark';
import { DISCORD_URL, GITHUB_URL } from '@/lib/shared';

// Docs opens the first page of the docs sidebar. Interactive tour, Examples, and Play return post-beta.
export const LINKS = [{ label: 'Docs', href: '/docs/learn/why-talia' }];

// Lives in lib/shared.ts so the docs' link rewrite (lib/remark-repo-links.ts) can use it too.
export { GITHUB_URL };

/** `docs`: full width, with the logo on the docs sidebar's left edge and the docs search (⌘K) before GitHub; from md up it stays at the top, with no rule
    under it, and the docs layout reserves its height (app/docs/layout.tsx). */
/** Primary nav links for the docs phone bar (app/docs/layout.tsx). */
export function SiteNavLinks() {
  return (
    <ul className="ms-3.5 flex gap-1 text-[15px]">
      {LINKS.map((l) => (
        <li key={l.href}>
          <Link href={l.href} className="t-nav-link inline-flex min-h-11 items-center px-2.5">
            {l.label}
          </Link>
        </li>
      ))}
    </ul>
  );
}

export function SiteNav({ variant = 'page' }: { variant?: 'page' | 'docs' }) {
  const docs = variant === 'docs';
  return (
    <header className={docs ? 't-grain z-40 bg-(--paper) max-md:hidden md:sticky md:top-0' : undefined}>
      <nav
        className={
          docs
            ? 'flex h-16 items-center gap-5 px-4 text-[15px]'
            : 'mx-auto flex h-16 max-w-[1260px] items-center gap-5 px-4 text-[15px] sm:px-6'
        }
        aria-label="Main"
      >
        <Link href="/" className="-mx-2 inline-flex min-h-11 items-center rounded-sm px-2" aria-label="Talia home">
          {/* About 17px cap height: the caps are three quarters of the wordmark's height. */}
          <Wordmark aria-hidden className="h-[23px] w-auto" />
        </Link>
        <ul className="flex gap-1">
          {LINKS.map((l) => (
            <li key={l.href}>
              <Link href={l.href} className="t-nav-link inline-flex min-h-11 items-center px-2.5">
                {l.label}
              </Link>
            </li>
          ))}
        </ul>
        <div className="-mr-3 ml-auto flex items-center">
          {docs && <FullSearchTrigger className="t-nav-search me-3" />}
          <a
            href={GITHUB_URL}
            aria-label="Talia on GitHub"
            className="t-icon-btn grid size-11 place-items-center rounded-lg text-(--ink-2)"
          >
            <GithubIcon className="size-[18px]" />
          </a>
          <a
            href={DISCORD_URL}
            aria-label="Talia on Discord"
            className="t-icon-btn grid size-11 place-items-center rounded-lg text-(--ink-2)"
          >
            <DiscordIcon className="size-[18px]" />
          </a>
          <ThemeToggle />
        </div>
      </nav>
    </header>
  );
}
