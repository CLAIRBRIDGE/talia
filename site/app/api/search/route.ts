import { createFromSource } from 'fumadocs-core/search/server';
import { SEARCH_ALIASES } from '@/lib/search-aliases';
import { source } from '@/lib/source';

export const revalidate = false;

export const { staticGET: GET } = createFromSource(source, {
  // https://docs.orama.com/docs/orama-js/supported-languages
  language: 'english',
  buildIndex(page) {
    const aliases = SEARCH_ALIASES[page.url] ?? [];
    const baseDesc = page.data.description ?? '';
    return {
      title: page.data.title,
      description: aliases.length ? `${baseDesc} ${aliases.join(' ')}`.trim() : baseDesc,
      url: page.url,
      id: page.url,
      structuredData: page.data.structuredData,
    };
  },
});
