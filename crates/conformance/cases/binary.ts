const storage = new ArrayBuffer(32);
const words = new Uint16Array(storage, 2, 4);
const view = new DataView(storage, 1, 16);
view.setUint16(1, 0x1234, true);
console.log("buffer", words[0], words.length, words.byteLength, words.byteOffset, words.buffer === storage);
console.log("width", Uint16Array.BYTES_PER_ELEMENT, words.BYTES_PER_ELEMENT);
console.log("view", ArrayBuffer.isView(view), ArrayBuffer.isView(words), ArrayBuffer.isView(storage), words instanceof Uint16Array);
view.setInt8(0, -1);
console.log("byte", view.getUint8(0), view.getInt8(0));
view.setInt32(2, -2);
console.log("int", view.getUint32(2, true), view.getInt32(2));
view.setFloat16(2, 0.125);
view.setFloat32(4, -2.25, true);
view.setFloat64(8, Math.PI);
console.log("float", view.getFloat16(2), view.getFloat32(4, true), view.getFloat64(8));
view.setBigUint64(1, 18446744073709551615n, true);
console.log("big", String(view.getBigInt64(1)), String(view.getBigUint64(1, true)));
view.setBigInt64(1, -9223372036854775808n);
console.log("minimum", String(view.getBigInt64(1)), String(view.getBigUint64(1, true)));

const signed = new BigInt64Array([9223372036854775808n, -1n, 18446744073709551617n]);
const unsigned = new BigUint64Array(signed.buffer);
console.log("bigint", signed.join(), unsigned.join(), String(unsigned[1]), String(signed[0]));
console.log("wrap", new Int8Array([128, -129]).join(), new Uint32Array([-1]).join(), new Int16Array([65535]).join());
console.log("clamp", new Uint8ClampedArray([-1, 0.5, 1.5, 2.5, 255.5, NaN]).join());
console.log("round", new Float16Array([65520, 1.00048828125, 2 ** -24]).join(), new Float32Array([1 / 3])[0], new Float64Array([1 / 3])[0]);

const a = new Int32Array([1, 2, 3, 4]);
const tail = a.subarray(1);
const copy = a.slice(1);
a.set(tail);
tail.fill(9, -1);
console.log("alias", a.join(), copy.join());

class Samples extends Int16Array {}
const samples = new Samples([1, 2]);
console.log("subclass", samples.slice() instanceof Samples, samples.subarray() instanceof Samples);
Object.setPrototypeOf(samples, Object.create(Int16Array.prototype));
console.log("prototype", Object.getPrototypeOf(samples.slice()) === Int16Array.prototype);

const raw = new Uint8Array(storage);
raw.set([1, 2, 3, 4]);
words.set(raw.subarray(0, 4));
console.log("overlap", words.join());
const invalidLength: any = { valueOf() { throw new Error("length read before alignment"); } };
try { new Uint32Array(storage, 2, invalidLength); } catch (e) { console.log("alignment", e instanceof RangeError); }
try { view.getFloat64(9); } catch (e) { console.log("offset", e instanceof RangeError); }
const short = new ArrayBuffer(4);
const detach: any = { valueOf() { short.transfer(); return 4; } };
try { new DataView(short, 1, detach); } catch (e) { console.log("extent", e instanceof RangeError); }
const buffers: any[] = [new ArrayBuffer(4), Object.create(ArrayBuffer.prototype)];
Object.setPrototypeOf(buffers[0], null);
for (const buffer of buffers) {
  console.log("brand", new Uint16Array(buffer).length);
  try { console.log("view length", new DataView(buffer).byteLength); }
  catch (e) { console.log("view error", e instanceof TypeError); }
}

const mapped = Uint16Array.from([1, 2, 3], value => value * 5);
console.log("statics", mapped.at(-1), Float32Array.of(1, 2, -3).join());
let conversions = 0;
const objects: any[] = [{ valueOf() { conversions++; return "257"; } }];
raw.set(objects);
console.log("coercion", raw[0], BigUint64Array.from(objects).join(), conversions);
words[-1] = objects[0];
console.log("index", Reflect.set(words, "-0", objects[0]), Reflect.defineProperty(words, "1.5", { value: objects[0] }), conversions);
console.log("define", Reflect.defineProperty(unsigned, "1", { value: objects[0] }), String(unsigned[1]), conversions);
const child = Object.create(words);
child[9] = objects[0];
console.log("inherited index", Object.hasOwn(child, "9"), conversions);
const separated = new Uint16Array(3);
const separator: any = { toString() { separated.buffer.transfer(); return "-"; } };
console.log("separator", separated.join(separator));
try { separated.toString(); } catch (e) { console.log("detached string", e instanceof TypeError); }
const visits = Uint32Array.of(1, 2);
visits.forEach((value, i, array) => {
  if (i === 0) array.buffer.transfer();
  console.log("visit", i, value);
});
const bigs = new BigInt64Array(3);
bigs.fill(-1n);
bigs[1] = 5n;
for (const el of bigs) console.log("iterate", String(el + 1n));
const dynamic: any = { array: new BigUint64Array([2n]) };
dynamic.array[0] = -1n;
console.log("dynamic", String(dynamic.array[0]), dynamic.array.join(), dynamic.array[1]);
try { bigs[0] = 4 as any; } catch (e) { console.log("write", e instanceof TypeError); }
try { new Uint32Array(bigs as any); } catch (e) { console.log("mix", e instanceof TypeError); }

try { new Uint8Array(new BigInt64Array(0) as any); } catch (e) { console.log("empty mix", e instanceof TypeError); }
try { view.setBigUint64(-1, 2 as any); } catch (e) { console.log("index before value", e instanceof RangeError); }

const moved = storage.transfer();
const larger = moved.transferToFixedLength(34);
console.log("detached", storage.detached, moved.byteLength, words.length, words[0]);
console.log("transfer", new Uint16Array(larger, 2, 4).join(), new Uint8Array(larger)[33]);
try { view.getUint8(0); } catch (e) { console.log("detached view", e instanceof TypeError); }

{
  const detach = (view: Uint8Array<ArrayBuffer>) => { const length = view.length; view.buffer.transfer(0); return length > 0 ? view[0] ?? "gone" : "empty"; };
  const during = (view: Uint8Array<ArrayBuffer>, value: any) => { let text = ""; for (let i = 0; i < view.length; i++) { text += value; text += view[i] ?? "gone"; } return text; };
  const shared = new Uint8Array([10, 20]);
  const text = new Uint8Array([65, 66]);
  const kept = text.buffer.transfer(4);
  console.log("detached reads", detach(new Uint8Array([10, 20])), during(shared, { toString() { shared.buffer.transfer(); return "s"; } }),
    "[" + new TextDecoder().decode(text) + "]", kept.byteLength);
  const listed: number[] = [1, 2, 3];
  Object.defineProperty(listed, Symbol.iterator, { value: function* () { yield 9; } });
  const holed: number[] = [1, 2, 3];
  delete holed[1];
  Reflect.setPrototypeOf(holed, Object.create(Array.prototype, { 1: { value: 6 } }));
  for (const source of [listed, holed]) console.log("iterated source", new Int16Array(source).join(), Uint8Array.from(source).join(), new Uint8Array(source).join());
  const changing: any[] = [{ valueOf() { changing[1] = 7; return 1; } }, 2];
  console.log("source snapshot", new Uint8Array(changing).join(), new Uint8Array(changing).join());
  const joined = new Uint8Array([1, 2]);
  Object.defineProperty(joined, "join", { value: () => "own" });
  const plain = new Uint8Array([1, 2]);
  Object.defineProperty(plain, "join", { value: 5 });
  console.log("text", joined.toString(), String(joined), plain.toString());
  (plain as any).at = () => 77;
  (view as any).getUint8 = () => 78;
  console.log("assigned members", plain.at(0), view.getUint8(0));
  const short = new Uint16Array([1, 2, 3]);
  Object.setPrototypeOf(short, Object.create(Object.prototype));
  const half: any = Uint16Array.prototype.slice.call(short, 1);
  console.log("default species", half instanceof Uint16Array, half.length);
}

{
  type Body = string | Uint8Array;
  const body = (n: number): Body => n > 1 ? "text" : new Uint8Array([1, 2, 3]);
  const maybe = (n: number): Body | null => n === 0 ? null : body(n);
  const parts: Body[] = [body(1), "part", body(2)];
  const message: { body: Body; note?: Body } = { body: body(2) };
  message.body = parts[0];
  message.note = "note";
  const boxed: any = { bytes: body(1), text: body(2) };
  const held = new Map<string, Body>([["text", "x"], ["bytes", new Uint8Array([7])]]);
  let items = "";
  for (const [name, value] of held) items += name + (typeof value === "string" ? value : value[0]);
  for (const part of parts) for (const item of part) items += item;
  const same = body(1);
  console.log("text-or-bytes", JSON.stringify(parts), message.body.length, message.note, items, boxed.bytes.length, boxed.text,
    same === body(1), same === same, body(2) === "text", new Set<Body>([same, same, "a", "a"]).size, same.slice(1).length);
  console.log("text-or-bytes", maybe(0), maybe(1)?.length, maybe(2) ?? "none", `${same}`, body(2) + "!", same instanceof Uint8Array, message.body !== structuredClone(message).body);
  const sources: Body[] = [new Uint8Array([1, 2]), "text"];
  const cloned = [structuredClone({ body: sources[0] }).body, structuredClone({ body: new Uint8Array([1, 2]) }).body];
  for (const copy of cloned) console.log("cloned bytes", copy instanceof Uint8Array, copy.length, copy === sources[0]);
  const original = new Uint8Array([1, 2]);
  const copied = structuredClone(original);
  original[0] = 5;
  console.log("cloned bytes", copied.join());
}

{
  type Data = string | Uint8Array;
  type Shape = { kind: "circle"; radius: number } | { kind: "square"; side: string };
  const load = (binary: boolean): Data => binary ? new Uint8Array([1, 2]) : "ab";
  const first = (data: Data) => data[0];
  const bytes = load(true);
  (bytes as Uint8Array)[1] = 7;
  if (bytes instanceof Uint8Array) bytes[0]++;
  const make = (round: boolean): Shape =>
    round ? { kind: "circle", radius: 1 } : { kind: "square", side: "s" };
  const field = (shape: Shape, key: string) => (shape as any)[key];
  console.log("union items", first(bytes), first(load(false)), (bytes as Uint8Array)[1],
    field(make(true), "radius"), field(make(false), "side"), field(make(false), "radius"));
}
