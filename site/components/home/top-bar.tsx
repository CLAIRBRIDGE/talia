import Link from 'next/link';
import { DiscordIcon } from '@/components/icons/discord';
import { GithubIcon } from '@/components/icons/github';
import { ThemeToggle } from '@/components/theme-toggle';
import { Wordmark } from '@/components/wordmark';
import { DISCORD_URL, GITHUB_URL } from '@/lib/shared';

/** The home page's bar: the wordmark, docs link, the two services, the theme. */
export function TopBar({ className = '' }: { className?: string }) {
  return (
    <nav aria-label="Main" className={`flex h-14 items-center gap-6 text-[15px] ${className}`}>
      <Link href="/" className="-mx-1 rounded-sm px-1 py-2" aria-label="Talia home">
        <Wordmark aria-hidden className="h-[21px] w-auto" />
      </Link>
      <Link
        href="/docs/learn/why-talia"
        className="t-nav-link -mx-2 inline-flex min-h-11 min-w-11 items-center justify-center px-2"
      >
        Docs
      </Link>
      <div className="-mr-3 ml-auto flex items-center">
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
  );
}
