import { DiscordIcon } from '@/components/icons/discord';
import { GithubIcon } from '@/components/icons/github';
import { DISCORD_URL, GITHUB_URL } from '@/lib/shared';
import { ReadingLink as Link } from './reading-link';

export function TopBar({ className = '' }: { className?: string }) {
  return (
    <nav aria-label="Main" className={`flex h-14 items-center gap-6 text-[15px] ${className}`}>
      <Link
        href="/docs/learn/why-talia"
        className="t-nav-link -mx-2 inline-flex min-h-11 min-w-11 items-center justify-center px-2"
      >
        Docs
      </Link>
      <Link href="/docs/development/changelog" className="t-nav-link -mx-2 inline-flex min-h-11 items-center px-2">
        <span>
          Changelog&nbsp;<span className="edition">0.7.0</span>
        </span>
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
      </div>
    </nav>
  );
}
