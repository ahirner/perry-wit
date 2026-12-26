
const d = new Date(1711929600000);
if (d.getTime() === 1711929600000) console.log("EPOCH_OK"); else console.log("EPOCH_FAIL");
console.log(d.toISOString());

const d2 = new Date(Date.now());
if (d2.getTime() > 1700000000000) console.log("DATE_NEW_OK"); else console.log("DATE_NEW_FAIL");

const now = Date.now();
if (now > 1700000000000) console.log("DATE_NOW_OK"); else console.log("DATE_NOW_FAIL");

for (const x of [0, 1, -0.5, 2.5, -2.5, 7, NaN]) {
  try {
    console.log("iso", new Date(x).toISOString());
  } catch (e) {
    console.log("iso", e instanceof RangeError);
  }
}

// UTC parsing, alias-visible mutation, calendar rollover and invalid values.
function inspect(input: string, delta: number): string {
  const date = new Date(input);
  const alias = date;
  const copy = new Date(date);
  const parsed = Date.parse(input);
  const original = date.getTime();
  const year = date.getUTCFullYear();
  const month = date.getUTCMonth();
  const day = date.getUTCDate();
  const weekday = date.getUTCDay();
  const hour = date.getUTCHours();
  const minute = date.getUTCMinutes();
  const second = date.getUTCSeconds();
  const ms = date.getUTCMilliseconds();
  const changed = date.setUTCDate(day + delta);
  const seen = alias.getTime();
  date.setUTCFullYear(2024, 1, 29);
  date.setUTCHours(25, -2, 70, 1001);
  const iso = alias.toISOString();
  const changedMonth = date.setUTCMonth(-1, 32);
  date.setUTCMinutes(63, -4, -1);
  date.setUTCSeconds(61, 1001);
  date.setUTCMilliseconds(-1);
  const final = date.toISOString();
  const utc = Date.UTC(99, -1, 32, 25, 61, 61, 1001);
  const constructed = new Date(99, -1, 32, 25, 61, 61, 1001).getTime();
  date.setTime(-0.4);
  const zero = 1 / date.getTime();
  date.setTime(NaN);
  const invalid = date.setUTCMonth(2);
  const invalidJson = date.toJSON();
  const recovered = date.setUTCFullYear(0);
  const embedded = JSON.stringify([new Date(0), new Date(NaN)]);
  return JSON.stringify({parsed, original, year, month, day, weekday, hour, minute, second, ms, changed, seen, copy: copy.getTime(), iso, changedMonth, final, utc, constructed, zero, invalid, invalidJson, recovered, embedded});
}
const dates: Array<[string, number]> = [
  ["1970-01-01T00:00:00.000Z", -1],
  ["1969-12-31T23:59:59.999Z", 32],
  ["2024-02-29T12:34:56.789+02:30", 365],
  ["2023-02-29", -31],
  ["2000-02-29T24:00Z", 0],
  ["0000-01-01", -366],
  ["-000001-12-31T23:59:59.999Z", 1],
  ["+275760-09-13T00:00:00.000Z", 0],
  ["-271821-04-20T00:00:00.000Z", 0],
  ["2024-13-01", 10],
];
for (const [input, delta] of dates) console.log("utc", inspect(input, delta));

// Setters convert their arguments in order after the receiver check, and an explicit
// `undefined` is present; a dynamic date reaches the same methods.
const order: string[] = [];
const field = (name: string, value: number) => ({ valueOf() { order.push(name); return value; } });
const fields = new Date(0);
console.log("set", fields.setUTCHours(field("h", 1) as any, field("m", 2) as any), order.join(","), fields.setUTCMonth(1, undefined));
const dynamic: any = new Date(86400000);
console.log("dynamic", dynamic.getUTCDate(), dynamic.setUTCDate(5), dynamic.getTime(), dynamic.toISOString());
try {
  dynamic.getUTCFullYear.call({});
} catch (e) {
  console.log("receiver", e instanceof TypeError, (e as Error).message);
}
const bytes = new Uint8Array(2);
console.log("brand", fields instanceof Date, (fields as any) instanceof Uint8Array, bytes instanceof Uint8Array, bytes.buffer instanceof ArrayBuffer, dynamic instanceof Date, (5 as any) instanceof Date);
const parsed: any = JSON.parse("[\"2021-01-01\", 1000]");
const primitive = { valueOf() { return 5; } };
console.log("construct", new Date(86400000).getTime(), new Date("2020-02-03T04:05:06.007Z").getTime(), new Date(fields).getTime(),
  new Date(parsed[0]).getTime(), new Date(parsed[1]).getTime(), new Date(primitive as any).getTime(),
  new Date(undefined as any).getTime(), Date.UTC(2020), Date.UTC(2020, 5), Date.UTC(2020, undefined as any), Date.UTC(2020, 1, 2, 3, 4, 5, 6));
const texts: any = JSON.parse("[]");
texts.push(new Date(Date.UTC(-1, 0)), new Date(NaN));
try { texts[0].toUTCString.call(5); } catch (e: any) { console.log(e.name, e.message); }
console.log("strings", new Date(Date.UTC(2024, 1, 29, 13, 5, 9)).toUTCString(), texts[0].toUTCString(), `${texts[1]}`, String(new Date(NaN)),
  `${new Date(8.64e15 + 1)}`, +texts[0], texts[0] - 1, new Date(8.64e15).toUTCString(), Date.UTC(-0.5), Date.UTC(99.9), Date.UTC(-1));
const DateValue: any = Date;
const called: any = Date();
const constructed = new DateValue(0);
console.log("constructor", typeof called, called.slice(-37), typeof DateValue, DateValue.length, DateValue.name, typeof DateValue.now(),
  DateValue.parse("2020-01-02T00:00:00Z"), DateValue.UTC(2020, 0), constructed instanceof Date, constructed.toISOString(), typeof DateValue(0),
  typeof DateValue.call(constructed), Date.prototype.constructor === Date, Object.getPrototypeOf(constructed) === Date.prototype,
  Object.getOwnPropertyNames(Date).join());

{
  const date = new Date(3);
  const source = { list: [1, { date, tags: new Set(["a"]) }], date, pattern: /a/g };
  const copy = structuredClone(source);
  date.setTime(9);
  const nested = copy.list[1] as { date: Date; tags: Set<string> };
  console.log("cloned dates", copy.date.getTime(), nested.date.getTime(), nested.tags.has("a"),
    copy.list.length, copy.pattern === source.pattern, copy.pattern.source);
}
