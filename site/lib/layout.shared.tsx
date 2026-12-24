import type { BaseLayoutProps } from 'fumadocs-ui/layouts/shared';
import { Wordmark } from '@/components/wordmark';

export function baseOptions(): BaseLayoutProps {
  return {
    themeSwitch: { enabled: false },
    nav: {
      // About 17px cap height: the caps are three quarters of the wordmark's height.
      title: <Wordmark className="h-[23px] w-auto" />,
    },
  };
}
