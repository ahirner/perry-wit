// Handbook generation and checks: every claim the build can execute is executed here, so a
// compiler change that invalidates a page fails the site build instead of shipping stale prose.
import { readFile, writeFile, readdir } from 'node:fs/promises';
import { dirname, join } from 'node:path';
import { execFileSync } from 'node:child_process';
import { createOnigurumaEngine } from '@shikijs/engine-oniguruma';
import { codeToTokensWithThemes, createShikiPrimitiveAsync } from '@shikijs/primitive';
import { compileRequest, encode } from './play/workspace.js';

// Languages highlighted at build time, by fence or `data-language` name. Other blocks stay plain.
const LANGUAGES = { ts: 'typescript', typescript: 'typescript', wit: 'wit', wat: 'wasm', sh: 'shellscript', rust: 'rust' };
const THEMES = { light: 'github-light-high-contrast', dark: 'github-dark-high-contrast' };

/** Write generated pages into `bookDir/src` and check snippets, listings and tables. */
export async function prepareBook({ repository, bookDir, generated, compiler, conformanceDoc }) {
  const pages = [join(repository, 'README.md')];
  for (const name of await readdir(join(repository, 'docs/src'))) if (name.endsWith('.md')) pages.push(join(repository, 'docs/src', name));
  const groups = new Map();
  const sources = new Map();
  for (const page of pages) {
    const text = await readFile(page, 'utf8');
    sources.set(page, text);
    for (const [, lang, id, body] of text.matchAll(/^```(wit|ts) check=([\w-]+)\n([\s\S]*?)^```$/gm)) {
      if (!groups.has(id)) groups.set(id, { page, files: {} });
      const group = groups.get(id);
      if (group.page !== page || group.files[lang]) throw new Error(`${page}: check=${id} needs exactly one wit and one ts block on one page`);
      group.files[lang] = await expandIncludes(body, dirname(page));
    }
  }
  const compiled = new Map();
  for (const [id, { page, files }] of groups) {
    if (!files.wit || !files.ts) throw new Error(`${page}: check=${id} needs both a wit and a ts block`);
    compiled.set(id, compile(compiler, `${page}#${id}`, files.ts, files.wit));
  }

  // A page including `ID-wat.md` gets the core module of check group ID, and every instruction
  // it names in a code span must occur in that module.
  for (const [page, text] of sources) {
    const listings = [...text.matchAll(/\{\{#include ([\w-]+)-wat\.md\}\}/g)].map(match => match[1]);
    if (listings.length === 0) continue;
    let printed = '';
    for (const id of listings) {
      const group = groups.get(id);
      if (!group) throw new Error(`${page}: no check=${id} snippets for ${id}-wat.md`);
      const core = compile(compiler, `${page}#${id}`, group.files.ts, group.files.wit, true).core;
      const wat = execFileSync('wasm-tools', ['print', '-'], { input: Buffer.from(core), encoding: 'utf8' }).trim();
      await writeFile(join(bookDir, 'src', `${id}-wat.md`), `\`\`\`wat\n${wat}\n\`\`\`\n`);
      printed += wat;
    }
    for (const [, instruction] of text.matchAll(/`([if](?:32|64)\.[a-z0-9_]+)`/g)) {
      if (!printed.includes(instruction)) throw new Error(`${page} names ${instruction}, which the generated listing lacks:\n${printed}`);
    }
  }

  // A table after `<!-- invoke: ID -->` lists calls into check group ID and their printed results.
  for (const [page, text] of sources) {
    for (const [, id, table] of text.matchAll(/<!-- invoke: ([\w-]+) -->\n((?:\|.*\n)+)/g)) {
      const component = compiled.get(id)?.component;
      if (!component) throw new Error(`${page}: invoke table needs check=${id} snippets`);
      const file = join(generated, `${id}.wasm`);
      await writeFile(file, component);
      for (const [, call, expected] of table.matchAll(/^\| `([^`]+)` \| (`[^`]*`|trap) \|/gm)) {
        const outcome = invoke(file, call);
        const wanted = expected === 'trap' ? 'trap' : expected.slice(1, -1);
        if (outcome !== wanted) throw new Error(`${page}: ${call} printed ${outcome}, the table says ${wanted}`);
      }
    }
  }

  await writeFile(join(generated, 'ARCHITECTURE.md'), await readFile(join(repository, 'ARCHITECTURE.md'), 'utf8'));
  await writeFile(join(bookDir, 'src/conformance-catalog.md'), conformanceDoc);
  await writeFile(join(bookDir, 'src/stdlib-inventory.md'), await inventory(repository, compiler));
  await writeFile(join(bookDir, 'src/embedding-example.rs'), doctest(await readFile(join(repository, 'src/api.rs'), 'utf8'), 'compile'));
}

/** Compile the homepage's TypeScript and WIT example and run its export once with Wasmtime. */
export async function checkHomepage({ html, generated, compiler }) {
  const section = html.match(/<section class="editors"[\s\S]*?<\/section>/)?.[0] ?? '';
  const [ts, wit] = [...section.matchAll(/<pre><code>([\s\S]*?)<\/code><\/pre>/g)].map(match => decodeHtml(match[1]));
  if (!ts || !wit) throw new Error('js/site/index.html needs a TypeScript and a WIT block in .editors');
  const component = compile(compiler, 'js/site/index.html', ts, wit).component;
  const file = join(generated, 'homepage.wasm');
  await writeFile(file, component);
  const greeting = invoke(file, 'greet("World")');
  if (greeting !== '"Hello, World"') throw new Error(`js/site/index.html example printed ${greeting}`);
}

/**
 * Highlight code to `<code>` contents. Text in a theme's default color stays bare, and every other
 * light and dark color pair becomes a class in `palette`, which `paletteStyle` defines.
 */
export async function codeHighlighter() {
  const load = async (kind, name) => (await import(`@shikijs/${kind}/${name}`)).default;
  const primitive = await createShikiPrimitiveAsync({
    themes: await Promise.all(Object.values(THEMES).map(name => load('themes', name))),
    langs: await Promise.all([...new Set(Object.values(LANGUAGES))].map(name => load('langs', name))),
    engine: createOnigurumaEngine(import('@shikijs/engine-oniguruma/wasm-inlined')),
  });
  const defaults = Object.values(THEMES).map(name => primitive.getTheme(name).fg.toLowerCase());
  return (text, language, palette) => codeToTokensWithThemes(primitive, text, { lang: LANGUAGES[language], themes: THEMES })
    .map(line => {
      const runs = [];
      for (const { content, variants } of line) {
        const colors = Object.keys(THEMES).map((theme, index) => (variants[theme].color ?? defaults[index]).toLowerCase());
        // Whitespace shows no color, so it extends the current run.
        const pair = /^\s*$/.test(content) ? runs.at(-1)?.pair ?? null
          : colors.every((color, index) => color === defaults[index]) ? null : colors.join(' ');
        if (pair && !palette.has(pair)) palette.set(pair, `t${palette.size}`);
        if (runs.at(-1)?.pair === pair) runs.at(-1).text += content;
        else runs.push({ pair, text: content });
      }
      return runs.map(({ pair, text }) => pair ? `<span class="${palette.get(pair)}">${encodeHtml(text)}</span>` : encodeHtml(text)).join('');
    })
    .join('\n');
}

/** A `<style>` element that gives each palette class its light and dark color. */
function paletteStyle(palette) {
  const rules = [...palette].map(([pair, name]) => {
    const [light, dark] = pair.split(' ');
    return `.${name}{--shiki-light:${light};--shiki-dark:${dark}}`;
  });
  return `<style>${rules.join('')}</style>\n`;
}

/** Highlight the homepage's `.editors` blocks by their `data-language`. */
export function highlightHomepage(html, highlight) {
  const palette = new Map();
  const highlighted = html.replace(/(<div data-language="(\w+)">[\s\S]*?<pre><code>)([\s\S]*?)(?=<\/code>)/g,
    (_, head, language, code) => head + highlight(decodeHtml(code), language, palette));
  return highlighted.replace('</head>', paletteStyle(palette) + '</head>');
}

/** Highlight the code blocks of every handbook page, marked so mdBook's highlight.js skips them. */
export async function highlightBook(directory, highlight) {
  for (const name of await readdir(directory)) {
    if (!name.endsWith('.html')) continue;
    const file = join(directory, name);
    const palette = new Map();
    const html = (await readFile(file, 'utf8')).replace(/<pre(?: class="playground")?><code class="language-(\w+)[^"]*">([\s\S]*?)<\/code><\/pre>/g, (block, language, code) => {
      if (!LANGUAGES[language]) return block;
      // Hidden lines are the `fn main` that mdBook wraps around Rust examples.
      const text = decodeHtml(code.replace(/<span class="boring">[^<]*<\/span>/g, '')).replace(/\n$/, '');
      return `<pre><code class="nohighlight">${highlight(text, language, palette)}</code></pre>`;
    });
    await writeFile(file, palette.size ? html.replace('</head>', paletteStyle(palette) + '</head>') : html);
  }
}

function encodeHtml(text) {
  return text.replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;');
}

function decodeHtml(html) {
  const entities = { lt: '<', gt: '>', quot: '"', '#39': "'", amp: '&' };
  return html.replace(/&(lt|gt|quot|#39|amp);/g, (_, name) => entities[name]);
}

/** Replace `{{#include path}}` lines with the file they name, relative to the page. */
async function expandIncludes(body, base) {
  const lines = [];
  for (const line of body.split('\n')) {
    const include = line.match(/^\{\{#include (.+)\}\}$/);
    lines.push(include ? (await readFile(join(base, include[1]), 'utf8')).trimEnd() : line);
  }
  return lines.join('\n');
}

/** Compile one snippet pair through the compiler component, naming the snippet on failure. */
function compile(compiler, label, ts, wit, coreOnly = false) {
  const worlds = [...wit.matchAll(/^world ([\w-]+)/gm)].map(match => match[1]);
  if (worlds.length !== 1) throw new Error(`${label}: expected one world, found ${worlds.length}`);
  const files = new Map([['src/index.ts', encode(ts)], ['wit/world.wit', encode(wit)]]);
  const request = compileRequest(files, 'src/index.ts', 'wit/world.wit', worlds[0]);
  try {
    return compiler.compile({ ...request, coreOnly });
  } catch (error) {
    throw new Error(`${label} failed to compile: ${error.message || String(error)}`);
  }
}

/** Run one `wasmtime --invoke` call and return its printed result, or `trap`. */
function invoke(file, call) {
  try {
    return execFileSync('wasmtime', ['run', '-C', 'cache=n', '-S', 'p3=y', '-W', 'component-model-async=y', '--invoke', call, file], { encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }).trim();
  } catch (error) {
    if (/wasm trap/.test(error.stderr ?? '')) return 'trap';
    throw new Error(`wasmtime --invoke '${call}' failed: ${error.stderr || error.message}`);
  }
}

/** The body of the doctest on `pub fn name` in a Rust source, without hidden lines. */
function doctest(source, name) {
  const before = source.slice(0, source.indexOf(`\npub fn ${name}(`)).split('\n');
  const docs = [];
  for (let i = before.length - 1; i >= 0 && before[i].startsWith('///'); i--) docs.unshift(before[i].replace(/^\/\/\/ ?/, ''));
  const fence = docs.join('\n').match(/```\n([\s\S]*?)```/);
  if (!fence) throw new Error(`src/api.rs: pub fn ${name} has no doctest`);
  return fence[1].split('\n').filter(line => line !== '#' && !line.startsWith('# ')).join('\n').trim() + '\n';
}

// Globals the inventory lists. Each statement must compile; the build compiles them all at once.
const GLOBALS = [
  ['Number', 'Number.isFinite', 'Number.isFinite(1)'],
  ['Number', 'Number.isInteger', 'Number.isInteger(1)'],
  ['Number', 'Number.isNaN', 'Number.isNaN(1)'],
  ['Number', 'Number.isSafeInteger', 'Number.isSafeInteger(1)'],
  ['Number', 'Number.parseInt', 'Number.parseInt("1")'],
  ['Number', 'Number.parseFloat', 'Number.parseFloat("1.5")'],
  ['Number', 'parseInt', 'parseInt("1")'],
  ['Number', 'parseFloat', 'parseFloat("1.5")'],
  ['Number', 'isNaN', 'isNaN(1)'],
  ['Number', 'Number()', 'Number("1")'],
  ['String', 'String()', 'String(1)'],
  ['String', 'String.fromCodePoint', 'String.fromCodePoint(65)'],
  ['Array', 'Array.isArray', 'Array.isArray([1])'],
  ['Array', 'Array.from', 'Array.from([1, 2])'],
  ['Array', 'Array.of', 'Array.of(1, 2)'],
  ['Object', 'Object.keys', 'Object.keys({ a: 1 })'],
  ['Object', 'Object.values', 'Object.values({ a: 1 })'],
  ['Object', 'Object.entries', 'Object.entries({ a: 1 })'],
  ['Object', 'Object.is', 'Object.is(1, 1)'],
  ['Object', 'structuredClone', 'structuredClone({ a: 1 })'],
  ['JSON', 'JSON.parse', 'JSON.parse("[1]") as number[]'],
  ['JSON', 'JSON.stringify', 'JSON.stringify({ a: 1 })'],
  ['Errors', 'Error', 'new Error("x")'],
  ['Errors', 'TypeError', 'new TypeError("x")'],
  ['Errors', 'RangeError', 'new RangeError("x")'],
  ['Errors', 'ReferenceError', 'new ReferenceError("x")'],
  ['Errors', 'SyntaxError', 'new SyntaxError("x")'],
  ['Promise', 'Promise', 'new Promise<number>(resolve => resolve(1))'],
  ['Promise', 'Promise.resolve', 'Promise.resolve(1)'],
  ['Promise', 'Promise.reject', 'Promise.reject(new Error("x")).catch(() => 0)'],
  ['Promise', 'Promise.all', 'await Promise.all([Promise.resolve(1)])'],
  ['Promise', 'Promise.allSettled', 'await Promise.allSettled([Promise.resolve(1)])'],
  ['Promise', 'Promise.race', 'await Promise.race([Promise.resolve(1)])'],
  ['Timers', 'setTimeout', 'setTimeout(() => {}, 1)'],
  ['Timers', 'setInterval', 'setInterval(() => {}, 1)'],
  ['Timers', 'setImmediate', 'setImmediate(() => {})'],
  ['Timers', 'clearTimeout', 'clearTimeout(undefined)'],
  ['Timers', 'clearInterval', 'clearInterval(undefined)'],
  ['Time', 'Date', 'new Date(0)'],
  ['Time', 'Date.now', 'Date.now()'],
  ['Time', 'Date.parse', 'Date.parse("2024-01-01")'],
  ['Time', 'Date.UTC', 'Date.UTC(2024, 0, 1)'],
  ['Time', 'performance.now', 'performance.now()'],
  ['Time', 'Temporal.Now.instant', 'Temporal.Now.instant()'],
  ['Time', 'Temporal.Now.plainDateISO', 'Temporal.Now.plainDateISO()'],
  ['Time', 'Temporal.Now.plainDateTimeISO', 'Temporal.Now.plainDateTimeISO()'],
  ['Time', 'Temporal.Now.timeZoneId', 'Temporal.Now.timeZoneId()'],
  ['Time', 'Temporal.Instant.from', 'Temporal.Instant.from("2024-01-01T00:00:00Z")'],
  ['Time', 'Temporal.Instant.fromEpochMilliseconds', 'Temporal.Instant.fromEpochMilliseconds(0)'],
  ['Time', 'Temporal.PlainDate.from', 'Temporal.PlainDate.from("2024-02-29")'],
  ['Time', 'Temporal.PlainDate.compare', 'Temporal.PlainDate.compare(Temporal.PlainDate.from("2024-02-29"), Temporal.PlainDate.from("2024-03-01"))'],
  ['Time', 'Temporal.PlainDateTime.from', 'Temporal.PlainDateTime.from("2024-02-29T10:00")'],
  ['Binary, text', 'ArrayBuffer', 'new ArrayBuffer(4)'],
  ['Binary, text', 'ArrayBuffer.isView', 'ArrayBuffer.isView(new Uint8Array(4))'],
  ...['Uint8', 'Uint8Clamped', 'Int8', 'Uint16', 'Int16', 'Uint32', 'Int32', 'Float16', 'Float32', 'Float64', 'BigInt64', 'BigUint64']
    .map(element => ['Binary, text', `${element}Array`, `new ${element}Array(4)`]),
  ['Binary, text', 'DataView', 'new DataView(new Uint8Array(4).buffer)'],
  ['Binary, text', 'TextEncoder', 'new TextEncoder()'],
  ['Binary, text', 'TextDecoder', 'new TextDecoder().decode(new Uint8Array(1))'],
  ['Collections', 'Map', 'new Map<string, number>()'],
  ['Collections', 'Set', 'new Set<number>()'],
  ['Collections', 'WeakMap', 'new WeakMap<object, number>()'],
  ['Collections', 'WeakSet', 'new WeakSet<object>()'],
  ['Collections', 'WeakRef', 'new WeakRef({})'],
  ['Collections', 'FinalizationRegistry', 'new FinalizationRegistry<number>(() => {})'],
  ['Number', 'BigInt', 'BigInt(1)'],
  ['Number', 'BigInt.asIntN', 'BigInt.asIntN(8, 255n)'],
  ['Number', 'BigInt.asUintN', 'BigInt.asUintN(8, 256n)'],
  ['Web', 'URL', 'new URL("https://example.test/a")'],
  ['Web', 'AbortController', 'new AbortController()'],
  ['Web', 'crypto.getRandomValues', 'crypto.getRandomValues(new Uint8Array(4))'],
  ['Web', 'crypto.randomUUID', 'crypto.randomUUID()'],
  ['Web', 'fetch', 'await fetch("https://example.test/")'],
  ['Web', 'Headers', 'new Headers()'],
  ['Web', 'Request', 'new Request("https://example.test/")'],
  ['Web', 'Response', 'new Response("x")'],
  ['Process', 'console.log', 'console.log("x")'],
  ['Process', 'console.info', 'console.info("x")'],
  ['Process', 'console.warn', 'console.warn("x")'],
  ['Process', 'console.error', 'console.error("x")'],
  ['Process', 'console.debug', 'console.debug("x")'],
  ['Process', 'process.env', 'process.env.HOME'],
  ['Process', 'process.exitCode', 'process.exitCode = 0'],
  ['Process', 'process.exit', 'process.exit(0)'],
];
const PROBE_WIT = 'package docs:probe;\n\nworld probe {\n  include wasi:cli/command@0.3.0;\n  import wasi:http/client@0.3.0;\n}\n';

function* builtinMembers(table) {
  for (const [, home, group] of table.matchAll(/^    ([A-Z]\w*) \{\n([\s\S]*?)^    \}/gm)) {
    for (const [, descriptor] of group.matchAll(/^        (\w.*);$/gm)) {
      if (!descriptor.includes('Throws(')) yield [home, descriptor];
    }
  }
}

/** The inventory: probed globals, then methods and module functions read from compiler tables. */
async function inventory(repository, compiler) {
  const lines = GLOBALS.map(([, , statement], index) => /^(console\.|process\.|clear(?:Timeout|Interval)\()/.test(statement) ? `${statement};` : `const probe${index} = ${statement};`);
  try {
    compile(compiler, 'inventory probe', lines.join('\n') + '\n', PROBE_WIT);
  } catch {
    const failing = GLOBALS.filter((_, index) => { try { compile(compiler, 'probe', lines[index] + '\n', PROBE_WIT); return false; } catch { return true; } });
    throw new Error(`Inventory globals no longer compile: ${failing.map(([, label]) => label).join(', ')}`);
  }
  const globals = new Map();
  for (const [group, label] of GLOBALS) globals.set(group, [...(globals.get(group) ?? []), label]);

  const table = await readFile(join(repository, 'crates/perry-input/src/builtin.rs'), 'utf8');
  const objects = await readFile(join(repository, 'runtime/abi/src/builtin.rs'), 'utf8');
  const receivers = new Map([...objects.matchAll(/^\s*\w+ "([^"]+)"(?: \| "[^"]+")* => (\w+Prototype)\b/gm)]
    .map(([, receiver, home]) => [home, receiver]));
  const accessors = [...table.matchAll(/^        (\w+), \w+, (?:number|bigint), \w+;$/gm)].map(([, element]) => element);
  if (!accessors.length) throw new Error('No DataView accessors in the standard-library inventory');
  const methods = new Map([
    ['DataView', new Set(accessors.flatMap(element => [`get${element}`, `set${element}`]))],
    [receivers.get('TypedArrayPrototype'), new Set(['BYTES_PER_ELEMENT'])],
  ]);
  const namespaces = new Map([...objects.matchAll(/^\s*"([^"]+)" => (\w+);$/gm)]
    .map(([, name, home]) => [home, { name, functions: [] }]));
  for (const [, name] of table.matchAll(/^\s*"([^"]+)" => Math\w+/gm)) {
    namespaces.get('Math').functions.push(name);
  }
  for (const [home, descriptor] of builtinMembers(table)) {
    if (namespaces.has(home)) {
      const member = /^(\w+), \d+ => \w+/.exec(descriptor);
      if (member) namespaces.get(home).functions.push(member[1]);
    }
    if (!home.endsWith('Prototype')) continue;
    const keys = descriptor.split(', alias ').map(binding => {
      const match = /^(\w+)(?:\("([^"]+)"\))?(?:,|$)/.exec(binding);
      if (!match) throw new Error(`Unknown built-in member key: ${binding}`);
      const [, kind, name = kind] = match;
      return kind.startsWith('Symbol') ? `[Symbol.${name}]` : name;
    });
    const owners = [home, ...[...descriptor.matchAll(/, also (\w+)/g)].map(([, owner]) => owner)];
    for (const owner of owners) {
      let receiver = receivers.get(owner);
      if (!receiver) throw new Error(`Unknown built-in prototype: ${owner}`);
      if (owner === 'ArrayPrototype' && descriptor.startsWith('Field(')) {
        receiver = 'RegExp match result';
      } else if (owner === 'ErrorPrototype' && descriptor.startsWith('Field(') && /=> suppressed/.test(descriptor)) {
        receiver = 'SuppressedError';
      }
      if (!methods.has(receiver)) methods.set(receiver, new Set());
      for (const key of keys) methods.get(receiver).add(key);
    }
  }
  if (!methods.has('Array') || !methods.has('String')) throw new Error('Missing built-in prototypes in the standard-library inventory');
  const imports = await readFile(join(repository, 'crates/perry-input/src/imports.rs'), 'utf8');
  const imported = module => [...imports.matchAll(new RegExp(`\\(Self::${module}, "([^"]+)"\\)`, 'g'))].map(([, name]) => name);
  const modules = [
    ...[...namespaces.values()].map(({ name, functions }) => [`\`${name}\``, functions]),
    ['`node:fs/promises`', imported('Fs')],
    ['`node:timers`', ['setTimeout', 'setInterval', 'setImmediate', 'clearTimeout', 'clearInterval']],
    ['`node:timers/promises`', imported('PromiseTimers')],
    ['`node:stream`', ['Writable.toWeb']],
  ];
  const empty = modules.filter(([, functions]) => !functions.length).map(([name]) => name);
  if (empty.length) throw new Error(`No functions in the standard-library inventory: ${empty.join(', ')}`);
  const code = names => [...names].map(name => `\`${name}\``).join(', ');
  return [
    '| Globals | |', '| :--- | :--- |', ...[...globals].map(([group, labels]) => `| ${group} | ${code(labels)} |`), '',
    '| Modules | Functions |', '| :--- | :--- |', ...modules.map(([name, functions]) => `| ${name} | ${code(functions)} |`), '',
    '| Receiver | Members |', '| :--- | :--- |', ...[...methods].map(([receiver, names]) => `| ${receiver} | ${code(names)} |`), '',
  ].join('\n');
}
