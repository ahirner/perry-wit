// Temporal PlainDate, PlainDateTime and Instant arithmetic, comparison, fields, timers and errors.
import { setTimeout } from "node:timers/promises";

const leap = Temporal.PlainDate.from("2024-02-29");
console.log("plain-date", leap.subtract({ days: 1 }).toString(), leap.add({ days: 1 }).toString(), leap.year, leap.month, leap.day, leap.dayOfWeek);
console.log("months", leap.add({ months: 1 }).toString(), leap.until(Temporal.PlainDate.from("2024-05-31"), { largestUnit: "months" }).months);
console.log("plain-date-time", Temporal.PlainDateTime.from("2024-03-01T12:30:00").subtract({ days: 2 }).toString());
const parsedInstant = Temporal.Instant.from("1970-01-01T00:00:02.500Z");
console.log("instant", parsedInstant.epochMilliseconds, parsedInstant.toString());
console.log("offset", Temporal.Instant.from("2024-01-01T00:00:00+01:00").toString());

for (const zone of ["+05:30", "-03:30", "+24:00", "Z"]) {
  try {
    const before = Temporal.Now.instant().epochMilliseconds;
    const local = Temporal.Now.plainDateTimeISO(zone).toString();
    const sampled = Temporal.Instant.from(local + zone).epochMilliseconds;
    const after = Temporal.Now.instant().epochMilliseconds;
    console.log("now", zone, before <= sampled && sampled <= after);
  } catch (e) {
    console.log("invalid-zone", zone, e instanceof RangeError);
  }
}
try {
  // @ts-expect-error Plain objects are invalid time zone identifiers.
  Temporal.Now.plainDateISO({ timeZone: "UTC" });
} catch (e) {
  console.log("zone-object", e instanceof TypeError);
}

const d1 = Temporal.PlainDate.from({ year: 2024, month: 2, day: 29 });
const d2 = Temporal.PlainDate.from({ year: 2024, month: 2, day: 31 }, { overflow: "constrain" });
const d3 = Temporal.PlainDate.from("2024-03-10");
console.log("fields", d1.toString(), d2.toString(), d1.until(d3).days, d3.until(d1).days);
console.log("compare", Temporal.PlainDate.compare(d1, d2), Temporal.PlainDate.compare(d1, d3), Temporal.PlainDate.compare(d3, d1));
function calendarFields(fields: { year: number; month: number; day: number }, duration: { months?: number; days?: number }, options: { overflow?: "constrain" | "reject" }, units: { largestUnit?: "day" | "month" }): string {
  const date = Temporal.PlainDate.from(fields, options).add(duration, options);
  const delta = date.until(Temporal.PlainDate.from("2024-05-31"), units);
  return `${date.toString()}:${delta.months}:${delta.days}`;
}
console.log("record-options",
  calendarFields({ year: 2024, month: 2, day: 31 }, { days: 1 }, {}, {}),
  calendarFields({ year: 2024, month: 2, day: 31 }, { months: undefined, days: 1 }, { overflow: undefined }, { largestUnit: undefined }),
  calendarFields({ year: 2024, month: 2, day: 29 }, { months: 1, days: undefined }, { overflow: "reject" }, { largestUnit: "month" }));
const fieldOrder: number[] = [];
function markedField(value: number): number { fieldOrder.push(value); return value; }
const evaluatedDate = Temporal.PlainDate.from(
  // @ts-expect-error Duplicate and unknown fields exercise object evaluation before Temporal conversion.
  { year: markedField(2024), ignored: markedField(99), month: markedField(2), day: markedField(1), day: markedField(31) },
  // @ts-expect-error The last duplicate controls overflow; unrelated fields still evaluate.
  { ignored: markedField(77), overflow: "reject", overflow: "constrain" });
console.log("field-order", evaluatedDate.toString(), fieldOrder.join(","));
for (const largestUnit of ["day", "weeks", "months", "years", "invalid"]) {
  try {
    // @ts-expect-error Exercise runtime validation of dynamic unit strings.
    const duration = d1.until(Temporal.PlainDate.from("2025-05-31"), { largestUnit });
    console.log("duration", largestUnit, duration.years, duration.months, duration.weeks, duration.days, duration.sign, duration.blank);
  } catch (e) {
    console.log("invalid-unit", e instanceof RangeError);
  }
}

// Values survive timer payloads; JSON and string forms agree.
const instant = Temporal.Instant.fromEpochMilliseconds(-1);
const date = Temporal.PlainDate.from("2024-02-28").add({ days: 1 });
const dateTime: Temporal.PlainDateTime = Temporal.PlainDateTime.from("2024-02-28T12:30:00.123456789").add({ days: 1 });
const observed = setTimeout(1, instant);
await setTimeout(2);
console.log("timer", (await observed).epochMilliseconds, instant.toJSON() === instant.toString(), date.toJSON() === date.toString(), dateTime.toJSON() === dateTime.toString());
console.log("date-time-fields", date.year, date.month, date.day, date.dayOfWeek, dateTime.hour, dateTime.minute, dateTime.millisecond, dateTime.microsecond, dateTime.nanosecond);
try {
  Temporal.PlainDate.from("x");
} catch (e) {
  console.log("invalid", e instanceof RangeError);
}
try {
  date.add({ days: 1.5 });
} catch (e) {
  console.log("fractional days", e instanceof RangeError);
}

console.log("date-time-object", Temporal.PlainDateTime.from({year:2024,month:2,day:29,hour:12}, {overflow:"reject"}).toString());

// Inspection, string conversion and the throwing valueOf of each kind.
console.log("inspect", instant, date, dateTime, `${date}`, String(dateTime));
function plus<T>(value: T) {
  try {
    console.log("plus", value + "");
  } catch (e) {
    console.log("valueOf", e instanceof TypeError);
  }
}
plus(instant);
plus(date);
plus(dateTime);
try {
  console.log("less", date < date);
} catch (e) {
  console.log("ordering", e instanceof TypeError);
}
