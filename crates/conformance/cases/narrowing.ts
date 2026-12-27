// Narrowing by `typeof`, tag and null checks ends where the narrowed local is assigned, and an
// assignment narrows to the assigned alternative.
type Shape = { tag: "circle"; val: number } | { tag: "label"; val: string };
type Holder = { shape: Shape };

function assertedLength(words: (string | null)[]) {
  try {
    const word = words[1]!;
    return word.length;
  } catch (error) {
    return error instanceof TypeError;
  }
}
console.log("asserted index", assertedLength(["a"]), assertedLength(["a", null]), assertedLength(["a", "bc"]));

try {
  const absent: any = null;
  absent[(console.log("key"), "x")] = (console.log("rhs"), 1);
} catch (error) {
  console.log("absent assignment", error instanceof TypeError);
}

function assignIndex(items: number[] | null) {
  try {
    items![(console.log("key"), 0)] = (console.log("rhs"), 7);
  } catch (error) {
    console.log("nullable assignment", error instanceof TypeError);
  }
}
assignIndex(null);
assignIndex([1]);

function reassigned(x: number | string): number {
  if (typeof x === "number") {
    x = "abc";
    return x.length;
  }
  return 0;
}

function afterEarlyExit(x: number | string): string {
  if (typeof x !== "number") {
    return "early";
  }
  x = "later";
  return `${x}`;
}

function arms(x: number | string, write: boolean): number {
  if (typeof x === "number") {
    if (write) {
      x = "abc";
      return x.length;
    }
    return x + 1;
  }
  return -1;
}

function loopBackEdge(x: number | string): string {
  let out = "";
  if (typeof x === "number") {
    for (let i = 0; i < 3; i++) {
      out += `${x};`;
      x = "s" + i;
    }
  }
  return out;
}

function callbackBackEdge(x: number | string): string {
  let out = "";
  if (typeof x === "number") {
    [1, 2, 3].forEach((n) => {
      out += `${x};`;
      x = "s" + n;
    });
  }
  return out;
}

function loopExit(x: number | string, n: number): string {
  while (n > 0) {
    n--;
    if (typeof x !== "number") {
      break;
    }
  }
  return `${x}`;
}

function catchScope(x: number | string): string {
  try {
    if (typeof x !== "number") {
      throw new Error("not a number");
    }
  } catch (e) {
    return `caught ${x}`;
  }
  return `${x}`;
}

function deferredBranch(flag: boolean): string {
  let value: string;
  if (flag) value = "left";
  else value = "right";
  return value;
}

function deferredCatch(fail: boolean): string {
  let value: string;
  try {
    if (fail) throw new Error("stop");
    value = "assigned";
  } catch {
    return "caught";
  }
  return value;
}

function deferredLoop(count: number): string {
  let value: string | undefined;
  for (let i = 0; i < count; i++) {
    if (i === 0) continue;
    value = "seen";
    break;
  }
  return value === undefined ? "unwritten" : value;
}

function deferredIteration(): number {
  let sum = 0;
  for (const current of [7, 9]) {
    let stored: number | undefined;
    if (stored !== undefined) return -1;
    stored = current;
    sum += stored;
  }
  return sum;
}

function readChunk(fail: boolean): number {
  let chunk;
  const absent = chunk === undefined;
  try {
    if (fail) throw new Error("no bytes");
    chunk = new Uint8Array([7]);
  } catch {
    return 0;
  }
  const output = new Uint8Array(1);
  output.set(chunk, 0);
  return (absent ? 100 : 0) + output[0];
}

class ChunkSource {
  read(): Uint8Array { return new Uint8Array([9]); }
  first(flag: boolean): number {
    let data;
    if (flag) data = this.read();
    else data = new Uint8Array([5]);
    return data[0];
  }
}

function joinedBytes(change: boolean): number {
  let chunk;
  const initiallyAbsent = chunk === undefined;
  if (change) chunk = new Uint8Array([7]);
  else chunk = new Uint8Array([9]);
  const replace = () => { chunk = new Uint8Array([11]); };
  if (change) replace();
  const out = new Uint8Array(1);
  out.set(chunk);
  return (initiallyAbsent ? 100 : 0) + out[0];
}

function joinedLength(bytes: Uint8Array, takeBytes: boolean): number {
  let value;
  if (takeBytes) value = bytes;
  else value = "éé";
  return value.length;
}

function joinedIdentity(bytes: Uint8Array, takeBytes: boolean): number {
  let value;
  if (takeBytes) value = bytes;
  else value = "abc";
  bytes[0] = 41;
  if (typeof value === "object") {
    const same = value === bytes;
    value[0] = value[0] + 1;
    return (same ? 100 : 0) + bytes[0];
  }
  return value.length;
}

function boxedLength(takeList: boolean): number {
  let value;
  if (takeList) value = [1, 2];
  else value = "abc";
  return value.length;
}

function capturedWrite(change: boolean): number {
  let value;
  value = 7;
  const setText = () => { value = "abc"; };
  if (change) setText();
  return String(value).length;
}

function bareRead(write: boolean): boolean {
  let value;
  if (write) value = "present";
  return value === undefined;
}

console.log(deferredBranch(true), deferredBranch(false));
console.log(deferredCatch(false), deferredCatch(true), bareRead(false), bareRead(true));
console.log(deferredLoop(0), deferredLoop(1), deferredLoop(2), deferredIteration());
console.log(readChunk(false), readChunk(true), capturedWrite(false), capturedWrite(true));

const bytes = new Uint8Array(4);
console.log(joinedBytes(false), joinedBytes(true), joinedLength(bytes, false), joinedLength(bytes, true), new ChunkSource().first(true));
console.log(joinedIdentity(bytes, false), joinedIdentity(bytes, true), boxedLength(false), boxedLength(true));

function retagged(): string {
  let shape: Shape = { tag: "circle", val: 1 };
  if (shape.tag === "circle") {
    shape = { tag: "label", val: "relabeled" };
    return shape.val;
  }
  return "circle";
}

function missingRadius(): string {
  let shape: { tag: "dot"; name: string } | { tag: "disc"; radius: number } = { tag: "dot", name: "origin" };
  const grow = () => { shape = { tag: "disc", radius: 5 }; };
  const radius = () => (shape as { radius?: number })?.radius;
  const before = shape.tag === "dot" ? (shape as { radius?: number })?.radius : 0;
  grow();
  return `${before} ${radius()}`;
}
console.log("missing-under-tag", missingRadius());

let retained: Holder | null = null;

function retain(holder: Holder): void {
  retained = holder;
}

function retainedTag(): string {
  if (retained !== null) {
    return retained.shape.tag;
  }
  return "none";
}

function describe(shape: Shape): string {
  return shape.tag === "label" ? shape.val : `circle ${shape.val}`;
}

function aliasWrite(holder: Holder): string {
  const other = holder;
  if (holder.shape.tag === "circle") {
    other.shape = { tag: "label", val: "renamed" };
    return describe(holder.shape);
  }
  return "label";
}

console.log(reassigned(1));
console.log(afterEarlyExit(2));
console.log(arms(1, true), arms(1, false), arms("x", false));
console.log(loopBackEdge(7));
console.log(callbackBackEdge(7));
console.log(loopExit("str", 0), loopExit(3, 2));
console.log(catchScope("str"), catchScope(4));
retain({ shape: { tag: "label", val: "kept" } });
console.log(retagged(), retainedTag());
console.log(aliasWrite({ shape: { tag: "circle", val: 2 } }));

const words = ["ab", "cd"];
let cursor = 0;
function readWord<T>(input: T[]): T | null {
  return cursor < input.length ? input[cursor++] : null;
}
function writeWord<M extends { length: number, toUpperCase(): string }>(message: M) {
  if (message.length <= 2) console.log(message.toUpperCase());
}
for (let message = readWord(words); message !== null; message = readWord(words)) {
  writeWord(message);
}
let lastWord: string | null = null;
cursor = 0;
lastWord = readWord(words);
if (lastWord !== null) console.log("last word length", measured(lastWord));
function measured<M extends { length: number }>(message: M) { return message.length; }
function guardedLength(message: string | null) {
  if (message === null) return 0;
  return measured(message);
}
console.log("guarded lengths", guardedLength("abc"), guardedLength(null));

type Attempt<T> = { ok: true; value: T } | { ok: false; error: string };
function readWordResult(word: string): Attempt<string> {
  return word.length > 0 ? { ok: true, value: word } : { ok: false, error: "empty" };
}
function copyWordResult(word: string): Attempt<string> {
  const attempt = readWordResult(word);
  return attempt.ok ? { ok: true, value: attempt.value } : { ok: false, error: attempt.error };
}
console.log(JSON.stringify(copyWordResult("ink")), JSON.stringify(copyWordResult("")));

type Tone = { tag: "steady"; val: boolean } | { tag: "notes"; val: number[] };
function audible(tone: Tone): boolean {
  return tone.tag === "steady" ? tone.val : tone.val.every(note => note > 0);
}
console.log("payload-branch", audible({ tag: "steady", val: false }), audible({ tag: "notes", val: [3, 5] }));

function selectMode(mode: number) {
  switch (mode) {
    case 0: return function(a?: number) { return arguments.length; };
    case 1: return function(a: number, b?: number): any {
      if (arguments.length >= 2) return a + (b as number);
      return (self: number) => self + a;
    };
    default: throw new RangeError("mode");
  }
}
const countArguments: any = selectMode(0);
const addArguments: any = selectMode(1);
console.log(countArguments(), countArguments(undefined), countArguments(0, 0, 0));
console.log(addArguments(40, 2), addArguments(2)(40));

const dynamicRecord = JSON.parse('{"text":"value","count":2,"flag":true,"list":[1]}');
for (const key of ["text", "count", "flag", "list"]) {
  const value = dynamicRecord[key];
  if (typeof value === "string") console.log("dynamic-typeof", key, value.endsWith("e"), value.length);
  else if (typeof value === "number") console.log("dynamic-typeof", key, value.toFixed(1));
  else if (typeof value === "boolean") console.log("dynamic-typeof", key, value ? "yes" : "no");
  else console.log("dynamic-typeof", key, typeof value);
}
function changingGetter(): any {
  let reads = 0;
  return {
    get x() {
      reads++;
      return reads === 1 ? "text" : 42;
    },
  };
}
// Each read of a dynamic property may run a getter, so a typeof guard does not narrow it.
const changing = changingGetter();
console.log("dynamic-getter", typeof changing.x === "string" && changing.x === "text", typeof changing.x);
const aliasedRecord = dynamicRecord;
function overwriteText(): boolean {
  aliasedRecord.text = 7;
  return true;
}
console.log("dynamic-member-write", typeof dynamicRecord.text === "string" && overwriteText() && typeof dynamicRecord.text);
function dynamicAliasWrite(text: string): string {
  const a = JSON.parse(text);
  const b = a;
  if (typeof a.x === "string") {
    b.x = 42;
    return typeof a.x;
  }
  return "none";
}
console.log("dynamic-alias", dynamicAliasWrite('{"x":"s"}'));
const noBytes: Uint8Array[] = [];
const noNumbers: number[] = [];
function caughtArray(): boolean {
  try {
    throw [1, 2];
  } catch (error) {
    return Array.isArray(error);
  }
}
console.log("caught-array", caughtArray());
console.log("absent-element", typeof noBytes[2] === "object", typeof noNumbers[1] === "number", typeof "ab"[5] === "string");
function byteTag(value: Uint8Array | string): string {
  if (typeof value === "object") return "bytes " + value.length;
  return "text " + value.toUpperCase();
}
console.log("builtin-typeof", typeof new Uint8Array(2), typeof new Date(0), byteTag(new Uint8Array(3)), byteTag("ab"));

// `instanceof` of a primitive, of a class without instances and of an empty rest element.
class Constructed {
  value = 1;
  read(): number {
    return this.value;
  }
}
class NeverConstructed {
  other = 2;
}
function classify<T>(x: T): number {
  if (x instanceof Constructed) {
    return x.read();
  } else if (x instanceof NeverConstructed) {
    return x.other;
  }
  return 0;
}
function classifyAll(n: number, ...xs: Constructed[]): number {
  if (xs.length === 0) {
    return n;
  }
  let sum = n;
  for (let i = 0; i < xs.length; i++) {
    sum += classify(xs[i]);
  }
  return sum;
}
console.log("instanceof", classifyAll(1), classifyAll(2, new Constructed()), classify("text"),
  classify(undefined), classify(5));
interface CaptureOptions {
  capture?: boolean;
}
// After a negative typeof guard, an optional chain reads the remaining case of the union.
function captures(options?: boolean | CaptureOptions | null): boolean {
  return typeof options === "boolean" ? options : options?.capture === true;
}
console.log("typeof-optional-chain", captures(true), captures({ capture: true }), captures(null),
  captures(), captures({}));
// An omitted argument is undefined; an `any` parameter a write of another type reaches holds
// dynamic values, and `arguments.length` counts the arguments as given.
function fallback(value: any, preferred?: any) {
  if (!preferred) { preferred = value; }
  return preferred;
}
function replaced(value: any, slot: any) { slot = value; return slot; }
function given<A, B>(first: A, second?: B): number { return arguments.length + (second === undefined ? 10 : 20); }
console.log("omitted-arguments", fallback(JSON.parse("1")), fallback(2, undefined), fallback(3, 4),
  replaced(JSON.parse("\"text\""), 2), replaced(5, undefined), given("x"), given("x", undefined), given("x", 1));
interface Link {
  id: number;
  next: Link | null;
}
class Chain {
  head: Link | null = null;
  size = 0;
  push(id: number): number {
    const link: Link = { id, next: null };
    if (!this.head) {
      this.head = link;
    } else {
      let last = this.head;
      while (last.next) last = last.next;
      last.next = link;
    }
    this.size++;
    return this.head.id;
  }
  cleared(link: Link): boolean {
    this.head = link;
    this.clear();
    return this.head === null;
  }
  clear(): void {
    this.head = null;
  }
}
const chain = new Chain();
chain.push(4);
console.log("assigned-field", chain.push(5), chain.head!.next!.id, chain.size, chain.cleared({ id: 1, next: null }));
function assigned(holder: { link: Link | null }, alias: { link: Link | null }): string {
  if (!holder.link) holder.link = { id: 6, next: null };
  const first = holder.link.id;
  holder.link = { id: 7, next: null };
  alias.link = null;
  return first + ":" + (holder.link === null);
}
const holder = { link: null };
console.log("assigned-alias", assigned(holder, holder), assigned({ link: null }, holder));
class Stepping {
  at = 0;
  get current(): Link | null {
    return this.at === 0 ? { id: 8, next: null } : null;
  }
  step(): boolean | number {
    if (!this.current) return -1;
    this.at++;
    try {
      return this.current!.id;
    } catch (error) {
      return error instanceof TypeError;
    }
  }
}
console.log("getter-after-test", new Stepping().step());
type Named = { name: string; tags: string[] };
type Result = { ok: true; value: Named } | { ok: false; error: string[] };
type Tree = { type: "leaf"; value: number } | { type: "branch"; value: Tree[] };
type Mark = { kind: "one"; at: Named } | { kind: "many"; at: Named[] } | { kind: "text"; at: string };
const label = (item: Named): string => { item.tags.push("t"); return item.name + item.tags.length; };
const listed = (items: string[]): number => items.push("n");
const settled = (result: Result): string => result.ok ? label(result.value) : "error" + listed(result.error);
const results: Result[] = [{ ok: true, value: { name: "a", tags: [] } }, { ok: false, error: ["e"] }];
console.log("shared-slot", results.map(settled).join(), results.map(settled).join(), JSON.stringify(results));
function grow(tree: Tree): number {
  if (tree.type === "leaf") return ++tree.value;
  const total = tree.value.reduce((sum, child) => sum + grow(child), 0);
  tree.value.push({ type: "leaf", value: total });
  return total;
}
const tree: Tree = { type: "branch", value: [{ type: "leaf", value: 1 }, { type: "branch", value: [{ type: "leaf", value: 2 }] }] };
console.log("shared-tree", grow(tree), grow(tree), JSON.stringify(tree));
function mark(target: Mark): void {
  if (target.kind === "one") label(target.at);
  else if (target.kind === "many") target.at.forEach(label);
  else target.at += "!";
}
const aliased: Named = { name: "p", tags: [] };
const marks: Mark[] = [{ kind: "one", at: aliased }, { kind: "many", at: [aliased, { name: "q", tags: [] }] }, { kind: "text", at: "r" }];
marks.forEach(mark);
console.log("shared-alias", JSON.stringify(marks), aliased.tags.length);
const either = (value: string[] | Named): string => Array.isArray(value) ? "list" + listed(value) : label(value);
console.log("literal-arm", either(["x"]), either({ name: "y", tags: [] }));
type Cell = { tag: "scalar"; val: string | number } | { tag: "flag"; val: boolean } | { tag: "empty" };
const cells: Cell[] = [{ tag: "scalar", val: "s" }, { tag: "scalar", val: 2 }, { tag: "flag", val: true }, { tag: "empty" }];
const shown = (cell: Cell): string => cell.tag === "scalar" ? typeof cell.val + cell.val : cell.tag === "flag" ? String(cell.val) : "none";
console.log("scalar-payload", cells.map(shown).join());

{
  const size = (read: () => any): any => { try { return read(); } catch (e) { return (e as Error).name; } };
  class Source {
    #held: { item: any } = { item: null };
    get held(): { item: any } { return this.#held; }
    fill(item: any) { this.#held = { item }; }
    pick(n: number): { size: number } { return n ? { size: n } : (null as any); }
  }
  const source = new Source();
  const before = size(() => source.held.item.size);
  source.fill({ size: 4 });
  const pick = (n: number): any => n ? { size: n } : null;
  const later = async (n: number): Promise<any> => pick(n);
  const rows: any[] = [null, { size: 2 }];
  console.log("declared-receiver", before, source.held.item.size, source.pick(1).size, size(() => source.pick(0).size),
    pick(1).size, size(() => pick(0)["size"]), rows[1].size, rows.map((row) => size(() => row.size)).join(), rows.find((row) => row !== null).size);
  later(3).then(async (value) => console.log("declared-receiver", value.size, (await later(5)).size));
}

{
  const parse = (text: string): any => JSON.parse(text);
  const unmatched = (shape: Shape): string => {
    switch (shape.tag) {
      case "circle": case "label": return shape.tag;
      default: { const rest: never = shape; return JSON.stringify(rest); }
    }
  };
  let cleared: null = null;
  cleared = parse("7");
  const failed = async (): Promise<never> => parse("[1]") as never;
  failed().then((value) => console.log("unchecked", unmatched(parse('{"tag":"square"}')), cleared, JSON.stringify(value)));
}

{
  const held = (kind: number) =>
    kind === 0 ? new Map([["k", 1]]) : kind === 1 ? new Date(5) : kind === 2 ? /a(b)/ : [kind];
  const told = [0, 1, 2, 3].map((kind) => {
    const value = held(kind);
    if (value instanceof Map) return value.get("k");
    if (value instanceof Date) return value.getTime();
    return value instanceof RegExp ? value.exec("cab")![1] : value[0];
  });
  const timer = (set: boolean) => (set ? setTimeout(() => {}, 0) : { set });
  console.log("mixed-storage", told.join(), typeof timer(true), JSON.stringify(timer(false)));
}

{
  const seen: (string | undefined)[] = [];
  for (let name: string | undefined = "a", turn = 0; turn < 2; turn++) {
    seen.push(name);
    name = undefined;
  }
  let bytes: any = new Uint8Array([1]);
  const first = bytes[0];
  bytes = seen.map(String).join();
  console.log("replaced-values", first, bytes);
}

{
  type Shape = { kind: "dot" } | { kind: "disc"; radius: number };
  const pick = (dot: boolean): Shape => dot ? { kind: "dot" } : { kind: "disc", radius: 2 };
  const [inherits, plain] = [pick(true), pick(false)];
  Object.setPrototypeOf(inherits, { radius: 7 });
  const radius = (shape: Shape) => (shape as { radius?: number }).radius;
  const written = pick(true);
  (written as any).label = "late";
  if (written.kind === "dot") console.log("guarded-members", typeof written.toString, (written as { label?: string }).label);
  console.log("inherited-members", radius(inherits), radius(plain), "radius" in inherits ? inherits.radius : "none");
}

{
  const cell: { text: string | null } = { text: "kept" };
  function* clearing() { cell.text = null; yield 1; }
  const steps = clearing();
  let held: string | number = "text";
  const replace = () => { held = 7; };
  held = "again";
  replace();
  if (cell.text !== null) {
    const { length } = cell.text;
    steps.next();
    console.log("called-writes", length, cell.text, typeof held, held + 1);
  }
  const left: { text: string | null } = { text: "left" }, right: { text: string | null } = { text: "right" };
  const clear = (target: { text: string | null }) => { target.text = null; };
  if (left.text !== null) {
    clear(Date.now() > 0 ? left : right);
    console.log("chosen-writes", left.text === null, right.text);
  }
}
