// Bundles the page into one HTML file, which `talia serve` embeds with include_str! (src/serve/mod.rs).
// `talia serve` sends this file as it is, so everything is inline and the policy below allows nothing else.

const TEMPLATE = (icon: string, style: string, script: string) => `<!doctype html>
<!-- Generated from serve-ui/. Edit serve-ui/src and run: bun run build -->
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width,initial-scale=1">
  <meta name="color-scheme" content="light dark">
  <meta name="talia-protocol" content="talia-serve-v1">
  <meta http-equiv="Content-Security-Policy" content="default-src 'none'; connect-src 'self'; img-src 'self' data:; font-src data:; style-src 'unsafe-inline'; script-src 'unsafe-inline'">
  <title>Talia workbench</title>
  <link rel="icon" type="image/svg+xml" href="${icon}">
  <style>${style}</style>
</head>
<body><script>${script}</script></body>
</html>
`;

/** The docs fonts, inlined. Each file is a variable font with the given weight range. */
const FONTS = [
  { family: 'Schibsted Grotesk', weight: '400 900', file: 'schibsted-grotesk-latin.woff2' },
  { family: 'JetBrains Mono', weight: '100 800', file: 'jetbrains-mono-latin.woff2' },
];

async function fontFaces(): Promise<string> {
  const faces = await Promise.all(
    FONTS.map(async ({ family, weight, file }) => {
      const bytes = await Bun.file(`${import.meta.dir}/src/fonts/${file}`).bytes();
      const data = Buffer.from(bytes).toString('base64');
      return `@font-face{font-family:"${family}";font-weight:${weight};src:url(data:font/woff2;base64,${data})format("woff2")}`;
    }),
  );
  return faces.join('');
}

export const BUN_VERSION = '1.4.3';

/** Returns the whole page. A closing tag inside the code would end the inline block early, so it is escaped. */
export async function bundle(): Promise<string> {
  if (Bun.version !== BUN_VERSION) {
    throw new Error(
      `this build needs Bun ${BUN_VERSION}, not ${Bun.version}: another version gives other bytes. Install it, for example with mise use bun@${BUN_VERSION}.`,
    );
  }
  const result = await Bun.build({
    entrypoints: [`${import.meta.dir}/src/main.tsx`],
    target: 'browser',
    format: 'iife',
    minify: true,
    // React's production build, unless NODE_ENV=development asks for its warnings.
    define: { 'process.env.NODE_ENV': JSON.stringify(process.env.NODE_ENV || 'production') },
  });
  if (!result.success) throw new AggregateError(result.logs, 'The build failed');
  let script = '';
  let style = '';
  for (const output of result.outputs) {
    if (output.path.endsWith('.js')) script = await output.text();
    if (output.path.endsWith('.css')) style = await output.text();
  }
  if (!script || !style) throw new Error('The build produced no script or no style');
  const icon = await Bun.file(`${import.meta.dir}/src/favicon.svg`).bytes();
  return TEMPLATE(
    `data:image/svg+xml;base64,${Buffer.from(icon).toString('base64')}`,
    (await fontFaces()) + style.replace(/<\/style/gi, '<\\/style'),
    script.replace(/<\/script/gi, '<\\/script'),
  );
}

if (import.meta.main) {
  const target = `${import.meta.dir}/../src/serve/ui.html`;
  const page = await bundle();
  await Bun.write(target, page);
  console.log(`${target}: ${page.length.toLocaleString('en-US')} bytes`);
}
