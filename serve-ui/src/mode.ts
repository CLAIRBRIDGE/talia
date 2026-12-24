// Only the site's standalone Workbench document opts in to recorded results.
// A live Workbench can itself run inside a frame.
export const recorded =
  typeof document !== 'undefined' && document.documentElement.hasAttribute('data-recorded');
export const embedded = recorded && Boolean(window.frameElement);
