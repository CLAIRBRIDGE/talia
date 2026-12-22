'use client';

import { useEffect, useRef, useState } from 'react';

/* Dev-only: live controls for the --code-* colours in app/tokens.css, on whatever page is open.
   Mounted from app/layout.tsx only when NODE_ENV is development. Kept for future tuning. */

type Role = 'keyword' | 'type' | 'literal' | 'string' | 'primed' | 'operator' | 'call';
// Each role: hue, chroma in light and in dark (cd), and a lightness shift from the base (dl) so roles can sit at
// slightly different brightness. Vividness is relative per hue, so each role gets its own chroma.
type Hue = { h: number; c: number; cd: number; dl: number; off: boolean };
type Config = { light: number; dark: number; roles: Record<Role, Hue> };

// `off` means the role falls back to its brand token: ink for keywords, the amber mark-ink for primed, ink-2 for
// logical operators. FALLBACK_CSS is what tokens.css then says.
const FALLBACK: Partial<Record<Role, string>> = {
  keyword: 'ink',
  primed: 'brand amber',
  operator: 'ink-2',
  call: 'ink',
};
const FALLBACK_CSS: Partial<Record<Role, string>> = {
  keyword: 'var(--ink)',
  primed: 'var(--mark-ink)',
  operator: 'var(--ink-2)',
  call: 'var(--ink)',
};
const ROLES: Role[] = ['keyword', 'type', 'literal', 'string', 'primed', 'operator', 'call'];
const SURFACE = { light: '#FEFDFB', dark: '#191713' };

const PRESETS: Record<string, Config> = {
  // Hues spread to 258 / 330 / 190 so type, literal and string differ by at least 0.11 ΔEok in both modes.
  Warm: {
    light: 0.48,
    dark: 0.8,
    roles: {
      keyword: { h: 300, c: 0.12, cd: 0.09, dl: 0, off: true },
      type: { h: 258, c: 0.13, cd: 0.09, dl: -0.02, off: false },
      literal: { h: 330, c: 0.16, cd: 0.1, dl: 0.01, off: false },
      string: { h: 190, c: 0.1, cd: 0.1, dl: 0.03, off: false },
      primed: { h: 85, c: 0.09, cd: 0.08, dl: 0, off: true },
      operator: { h: 220, c: 0.1, cd: 0.08, dl: 0, off: true },
      call: { h: 280, c: 0.05, cd: 0.04, dl: -0.08, off: false },
    },
  },
  // The previous Warm, for comparison.
  'Warm v1': {
    light: 0.48,
    dark: 0.8,
    roles: {
      keyword: { h: 300, c: 0.12, cd: 0.09, dl: 0, off: true },
      type: { h: 255, c: 0.12, cd: 0.09, dl: 0, off: false },
      literal: { h: 305, c: 0.12, cd: 0.09, dl: 0, off: false },
      string: { h: 195, c: 0.09, cd: 0.0675, dl: 0, off: false },
      primed: { h: 85, c: 0.09, cd: 0.08, dl: 0, off: true },
      operator: { h: 220, c: 0.1, cd: 0.08, dl: 0, off: true },
      call: { h: 280, c: 0.05, cd: 0.04, dl: -0.08, off: true },
    },
  },
  Oxocarbon: {
    light: 0.5,
    dark: 0.78,
    roles: {
      keyword: { h: 300, c: 0.14, cd: 0.126, dl: 0, off: false },
      type: { h: 255, c: 0.14, cd: 0.126, dl: 0, off: false },
      literal: { h: 235, c: 0.12, cd: 0.108, dl: 0, off: false },
      string: { h: 195, c: 0.1, cd: 0.09, dl: 0, off: false },
      primed: { h: 345, c: 0.14, cd: 0.126, dl: 0, off: false },
      operator: { h: 220, c: 0.12, cd: 0.108, dl: 0, off: false },
      call: { h: 220, c: 0.08, cd: 0.07, dl: 0, off: false },
    },
  },
  Ink: {
    light: 0.42,
    dark: 0.8,
    roles: {
      keyword: { h: 85, c: 0, cd: 0, dl: 0, off: true },
      type: { h: 85, c: 0.012, cd: 0.01, dl: 0, off: false },
      literal: { h: 85, c: 0.012, cd: 0.01, dl: 0, off: false },
      string: { h: 85, c: 0.012, cd: 0.01, dl: 0, off: false },
      primed: { h: 85, c: 0.09, cd: 0.08, dl: 0, off: true },
      operator: { h: 85, c: 0, cd: 0, dl: 0, off: true },
      call: { h: 85, c: 0, cd: 0, dl: 0, off: true },
    },
  },
};

/* ---------- OKLCH → sRGB, with chroma reduced until the colour fits the gamut ---------- */

function oklchToRgb(L: number, C: number, h: number) {
  const a = C * Math.cos((h * Math.PI) / 180);
  const b = C * Math.sin((h * Math.PI) / 180);
  const l = (L + 0.3963377774 * a + 0.2158037573 * b) ** 3;
  const m = (L - 0.1055613458 * a - 0.0638541728 * b) ** 3;
  const s = (L - 0.0894841775 * a - 1.291485548 * b) ** 3;
  return [
    4.0767416621 * l - 3.3077115913 * m + 0.2309699292 * s,
    -1.2684380046 * l + 2.6097574011 * m - 0.3413193965 * s,
    -0.0041960863 * l - 0.7034186147 * m + 1.707614701 * s,
  ];
}

const inGamut = (rgb: number[]) => rgb.every((v) => v >= -1e-4 && v <= 1 + 1e-4);

function toHex(L: number, C: number, h: number) {
  let c = C;
  while (c > 0 && !inGamut(oklchToRgb(L, c, h))) c -= 0.002;
  const rgb = oklchToRgb(L, Math.max(c, 0), h).map((v) => {
    const x = Math.min(Math.max(v, 0), 1);
    return x > 0.0031308 ? 1.055 * x ** (1 / 2.4) - 0.055 : 12.92 * x;
  });
  const hex = `#${rgb
    .map((v) =>
      Math.round(v * 255)
        .toString(16)
        .padStart(2, '0'),
    )
    .join('')
    .toUpperCase()}`;
  return { hex, chroma: Math.max(c, 0), clipped: c < C - 1e-6 };
}

function contrast(a: string, b: string) {
  const lum = (hex: string) => {
    const [r, g, bl] = [1, 3, 5].map((i) => {
      const v = Number.parseInt(hex.slice(i, i + 2), 16) / 255;
      return v <= 0.04045 ? v / 12.92 : ((v + 0.055) / 1.055) ** 2.4;
    });
    return 0.2126 * r + 0.7152 * g + 0.0722 * bl;
  };
  const [hi, lo] = [lum(a), lum(b)].sort((x, y) => y - x);
  return (hi + 0.05) / (lo + 0.05);
}

function resolve(config: Config, role: Role, mode: 'light' | 'dark') {
  const { h, c, cd, dl } = config.roles[role];
  const L = +((mode === 'light' ? config.light : config.dark) + dl).toFixed(3);
  const C = mode === 'light' ? c : cd;
  return { ...toHex(L, C, h), L, C };
}

function css(config: Config) {
  const block = (mode: 'light' | 'dark') =>
    ROLES.filter((role) => !config.roles[role].off)
      .map((role) => `--code-${role}: ${resolve(config, role, mode).hex};`)
      .join(' ');
  return `:root:not(.dark) { ${block('light')} } :root.dark { ${block('dark')} }`;
}

function tokensCss(config: Config) {
  const lines = (mode: 'light' | 'dark') =>
    ROLES.map((role) => {
      const name = `--code-${role}:`.padEnd(18);
      if (config.roles[role].off) return `  ${name}${FALLBACK_CSS[role]};`;
      const r = resolve(config, role, mode);
      return `  ${name}${r.hex}; /* oklch(${r.L} ${+r.chroma.toFixed(3)} ${config.roles[role].h}) */`;
    }).join('\n');
  return `/* light */\n${lines('light')}\n/* dark */\n${lines('dark')}`;
}

const STORE = 'talia-dev-code-colors-v2';

export function CodeColorsPanel() {
  const [config, setConfig] = useState<Config>(PRESETS.Oxocarbon);
  // Docked (collapsed to one button) until opened; the choice survives reloads.
  const [open, setOpenState] = useState(false);
  const [copied, setCopied] = useState(false);
  const style = useRef<HTMLStyleElement | null>(null);

  const setOpen = (next: boolean) => {
    setOpenState(next);
    try {
      localStorage.setItem(`${STORE}-open`, next ? '1' : '');
    } catch {}
  };

  useEffect(() => {
    try {
      if (localStorage.getItem(`${STORE}-open`)) setOpenState(true);
      const saved = localStorage.getItem(STORE);
      // Merge over the defaults, so a config saved before a role existed still has every role.
      if (saved) {
        const parsed = JSON.parse(saved) as Config;
        const roles = Object.fromEntries(
          ROLES.map((role) => [role, { ...PRESETS.Oxocarbon.roles[role], ...parsed.roles?.[role] }]),
        ) as Config['roles'];
        setConfig({ ...PRESETS.Oxocarbon, ...parsed, roles });
      }
    } catch {}
  }, []);

  useEffect(() => {
    // React's dev double-mount removes the element once, so check it is still in the page, not just set.
    if (!style.current?.isConnected) {
      style.current = document.createElement('style');
      style.current.dataset.dev = 'code-colors';
      document.head.append(style.current);
    }
    style.current.textContent = css(config);
    try {
      localStorage.setItem(STORE, JSON.stringify(config));
    } catch {}
  }, [config]);

  useEffect(() => () => style.current?.remove(), []);

  const setRole = (role: Role, patch: Partial<Hue>) =>
    setConfig((c) => ({ ...c, roles: { ...c.roles, [role]: { ...c.roles[role], ...patch } } }));

  const copy = async () => {
    await navigator.clipboard.writeText(tokensCss(config));
    setCopied(true);
    setTimeout(() => setCopied(false), 1200);
  };

  if (!open)
    return (
      <aside className="dev-panel" data-docked="" aria-label="Code colour controls (dev only)">
        <button type="button" onClick={() => setOpen(true)} aria-expanded={false}>
          Code colours
        </button>
        <style>{PANEL_CSS}</style>
      </aside>
    );

  return (
    <aside className="dev-panel" aria-label="Code colour controls (dev only)">
      <div className="dev-panel-head">
        <strong>Code colours</strong>
        <button type="button" onClick={() => setOpen(false)} aria-expanded={true}>
          Hide
        </button>
      </div>
      {open && (
        <>
          <div className="dev-panel-row">
            {Object.keys(PRESETS).map((name) => (
              <button key={name} type="button" onClick={() => setConfig(PRESETS[name])}>
                {name}
              </button>
            ))}
          </div>
          <Slider
            label="L light"
            min={0.3}
            max={0.65}
            step={0.01}
            value={config.light}
            onChange={(light) => setConfig((c) => ({ ...c, light }))}
          />
          <Slider
            label="L dark"
            min={0.6}
            max={0.92}
            step={0.01}
            value={config.dark}
            onChange={(dark) => setConfig((c) => ({ ...c, dark }))}
          />
          {ROLES.map((role) => {
            const r = config.roles[role];
            const light = resolve(config, role, 'light');
            const dark = resolve(config, role, 'dark');
            return (
              <fieldset key={role} className="dev-panel-role">
                <legend>
                  <span className="dev-swatch" style={{ background: r.off ? 'transparent' : light.hex }} />
                  <span className="dev-swatch" style={{ background: r.off ? 'transparent' : dark.hex }} />
                  {role}
                  {FALLBACK[role] && (
                    <label>
                      <input
                        type="checkbox"
                        checked={r.off}
                        onChange={(e) => setRole(role, { off: e.target.checked })}
                      />
                      {FALLBACK[role]}
                    </label>
                  )}
                </legend>
                {!r.off && (
                  <>
                    <Slider label="hue" min={0} max={360} step={1} value={r.h} onChange={(h) => setRole(role, { h })} />
                    <Slider
                      label="C light"
                      min={0}
                      max={0.2}
                      step={0.005}
                      value={r.c}
                      onChange={(c) => setRole(role, { c })}
                    />
                    <Slider
                      label="C dark"
                      min={0}
                      max={0.2}
                      step={0.005}
                      value={r.cd}
                      onChange={(cd) => setRole(role, { cd })}
                    />
                    <Slider
                      label="L shift"
                      min={-0.08}
                      max={0.08}
                      step={0.01}
                      value={r.dl}
                      onChange={(dl) => setRole(role, { dl })}
                    />
                    <div className="dev-panel-meta">
                      {light.hex} {contrast(light.hex, SURFACE.light).toFixed(1)}:1{light.clipped ? ' (gamut)' : ''} ·{' '}
                      {dark.hex} {contrast(dark.hex, SURFACE.dark).toFixed(1)}:1{dark.clipped ? ' (gamut)' : ''}
                    </div>
                  </>
                )}
              </fieldset>
            );
          })}
          <button type="button" className="dev-panel-copy" onClick={copy}>
            {copied ? 'Copied tokens.css lines' : 'Copy for tokens.css'}
          </button>
        </>
      )}
      <style>{PANEL_CSS}</style>
    </aside>
  );
}

function Slider(props: {
  label: string;
  min: number;
  max: number;
  step: number;
  value: number;
  onChange: (v: number) => void;
}) {
  return (
    <label className="dev-panel-slider">
      <span>{props.label}</span>
      <input
        type="range"
        min={props.min}
        max={props.max}
        step={props.step}
        value={props.value}
        onChange={(e) => props.onChange(Number(e.target.value))}
      />
      <output>{props.value}</output>
    </label>
  );
}

// Harness chrome, not the design being judged: neutral, unbranded, the same in light and dark.
const PANEL_CSS = `
.dev-panel { position: fixed; bottom: 16px; right: 16px; z-index: 2147483646; width: 280px; max-height: calc(100vh - 32px);
  overflow-y: auto; padding: 10px 12px; border-radius: 12px; background: rgba(10,10,10,0.86); color: rgba(255,255,255,0.86);
  -webkit-backdrop-filter: blur(12px) saturate(1.4); backdrop-filter: blur(12px) saturate(1.4);
  box-shadow: 0 0 0 1px rgba(255,255,255,0.08) inset, 0 8px 24px rgba(0,0,0,0.24);
  font: 12px/1.4 -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; -webkit-font-smoothing: antialiased; }
.dev-panel button { font: inherit; color: inherit; background: rgba(255,255,255,0.1); border: 0; border-radius: 6px; padding: 4px 8px; cursor: pointer; }
.dev-panel button:hover { background: rgba(255,255,255,0.18); }
.dev-panel button:focus-visible, .dev-panel input:focus-visible { outline: 2px solid rgba(255,255,255,0.4); outline-offset: 2px; }
.dev-panel[data-docked] { width: auto; padding: 4px; border-radius: 999px; }
.dev-panel[data-docked] button { height: 28px; padding: 0 12px; border-radius: 999px; background: transparent; color: rgba(255,255,255,0.7); }
.dev-panel[data-docked] button:hover { color: #fff; background: rgba(255,255,255,0.12); }
.dev-panel-head { display: flex; justify-content: space-between; align-items: center; }
.dev-panel-row { display: flex; gap: 6px; margin: 8px 0; }
.dev-panel-slider { display: grid; grid-template-columns: 56px 1fr 44px; align-items: center; gap: 6px; margin: 2px 0; }
.dev-panel-slider output { text-align: right; font-variant-numeric: tabular-nums; color: rgba(255,255,255,0.6); }
.dev-panel-role { border: 0; border-top: 1px solid rgba(255,255,255,0.1); margin: 8px 0 0; padding: 6px 0 0; }
.dev-panel-role legend { display: flex; align-items: center; gap: 6px; padding: 0; font-weight: 600; width: 100%; }
.dev-panel-role legend label { margin-left: auto; font-weight: 400; display: flex; gap: 4px; align-items: center; color: rgba(255,255,255,0.6); }
.dev-swatch { width: 10px; height: 10px; border-radius: 3px; box-shadow: 0 0 0 1px rgba(255,255,255,0.25) inset; }
.dev-panel-meta { color: rgba(255,255,255,0.55); font-variant-numeric: tabular-nums; margin-top: 2px; }
.dev-panel-copy { width: 100%; margin-top: 10px; }
`;
