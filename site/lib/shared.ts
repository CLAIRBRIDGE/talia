import { createGetUrl } from 'fumadocs-core/source';

export const appName = 'Talia';
/** The site's public address: the base of the absolute links in the social-preview tags of every page. */
export const SITE_URL = 'https://talia.run';
// Private until launch; the site is built for launch day, when it's public.
export const GITHUB_URL = 'https://github.com/CLAIRBRIDGE/talia';
export const DISCORD_URL = 'https://discord.gg/4RF8W5gpVp';
export const docsRoute = '/docs';
export const docsImageRoute = '/og/docs';
export const docsContentRoute = '/llms.mdx/docs';

const getContentUrl = createGetUrl(docsContentRoute);

export function getPageMarkdownUrl(page: { slugs: string[]; locale?: string }) {
  const segments = [...page.slugs, 'content.md'];

  return { segments, url: getContentUrl(segments, page.locale) };
}

const getImageUrl = createGetUrl(docsImageRoute);

export function getPageImageUrl(page: { slugs: string[]; locale?: string }) {
  const segments = [...page.slugs, 'image.png'];

  return { segments, url: getImageUrl(segments, page.locale) };
}
