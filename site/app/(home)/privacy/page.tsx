import type { Metadata } from 'next';
import type { ReactNode } from 'react';

/* The privacy notice, sized to what the site does. Checked against the code on 2026-11-02: static export, no cookies,
   no analytics, no forms, fonts bundled, the model view and the search index run in the browser. Hosting: static
   files in a Cloudflare R2 bucket, so CLAIRBRIDGE keeps no access logs; Cloudflare handles visitors' IP addresses to
   deliver the files, under its own policy. Turning on Logpush, Web Analytics or a Worker that logs would change this
   page. Draft copy; get it checked before launch. */

export const metadata: Metadata = {
  title: 'Privacy',
  description: 'talia.run keeps no logs, sets no cookies and runs no analytics.',
};

function H2({ children }: { children: ReactNode }) {
  return <h2 className="t-balance mt-10 font-serif text-[22px] leading-[1.25] font-semibold">{children}</h2>;
}

export default function PrivacyPage() {
  return (
    <main className="mx-auto w-full max-w-[1260px] px-4 pb-32 sm:px-6">
      <article className="max-w-[65ch] pt-10 text-[16px] leading-[1.6] text-(--ink-2) sm:pt-14 [&_p]:mt-4 [&_ul]:mt-4">
        <h1 className="font-serif text-[34px] leading-[1.12] font-semibold tracking-[-0.012em] text-(--ink) sm:text-[48px]">
          Privacy
        </h1>
        <p className="text-[14px] text-(--muted)">Last updated 2 November 2026</p>

        <p>
          This notice covers talia.run and the install script it serves. Both are run by CLAIRBRIDGE, under
          Thailand&rsquo;s Personal Data Protection Act B.E. 2562 (PDPA).
        </p>

        <H2>We collect nothing</H2>
        <p>
          This site has no accounts, no forms, no cookies and no analytics, and we keep no logs of who visits it or who
          runs the install script.
        </p>

        <H2>What stays on your device</H2>
        <ul className="list-disc space-y-2 pl-5">
          <li>The model view and the search run in your browser. What you type into them is not sent to us.</li>
          <li>
            Your browser keeps two settings for this site: light or dark theme, and whether the headline animation has
            played during this visit. Neither is sent to us.
          </li>
        </ul>

        <H2>Who delivers the site</H2>
        <p>
          The site&rsquo;s files are served by Cloudflare. Like any web host, Cloudflare receives your IP address when
          your browser asks for a page, and handles it under the{' '}
          <a href="https://www.cloudflare.com/privacypolicy/" className="t-nav-link underline underline-offset-2">
            Cloudflare Privacy Policy
          </a>
          . We do not get those logs.
        </p>

        <H2>Questions</H2>
        <p>
          Write to{' '}
          <a href="mailto:privacy@clairbridge.tech" className="t-nav-link underline underline-offset-2">
            privacy@clairbridge.tech
          </a>
          . If you are not satisfied with our answer, you can complain to Thailand&rsquo;s Personal Data Protection
          Committee.
        </p>

        <H2>Changes</H2>
        <p>If the site starts to collect anything, this page will say so before it does.</p>
      </article>
    </main>
  );
}
