declare function regex_split(text: string, regex: RegExp): (string | undefined)[];
declare function regex_replace(text: string, regex: RegExp, replacement: string): string;
declare function regex_exec_from(text: string, regex: RegExp, start: number): (string | undefined)[] | null;
declare function regex_set_last_index(regex: RegExp, value: number): void;
declare function regex_test(text: string, regex: RegExp): boolean;
declare function regex_exec(text: string, regex: RegExp): (string | undefined)[] | null;
declare function regex_match(text: string, regex: RegExp): (string | undefined)[] | null;
declare function regex_search(text: string, regex: RegExp): number;
declare function regex_flags(regex: RegExp): string;
declare function regex_source(regex: RegExp): string;

declare function captureFree<T>(pattern: T): boolean;
declare function regex_split_strings(text: string, regex: RegExp): string[];

export function regexTest<T>(this: unknown, value: T): boolean {
  return regex_test(textOr(value, "undefined"), this);
}
export function regexExec<T>(this: unknown, value: T) {
  return regex_exec(textOr(value, "undefined"), this);
}
export function regexFlags(this: unknown): string {
  if (representedAs<RegExp>(this)) return regex_flags(this);
  if (!isObject(this)) throw new TypeError("RegExp.prototype.flags requires an object receiver");
  return (this.hasIndices ? "d" : "") +
    (this.global ? "g" : "") +
    (this.ignoreCase ? "i" : "") +
    (this.multiline ? "m" : "") +
    (this.dotAll ? "s" : "") +
    (this.unicode ? "u" : "") +
    (this.unicodeSets ? "v" : "") +
    (this.sticky ? "y" : "");
}
function regexFlag<T>(value: T, flag: string) {
  if (!representedAs<RegExp>(value) && value === RegExp.prototype) return undefined;
  return regex_flags(value).includes(flag);
}
export function regexHasIndices(this: unknown) { return regexFlag(this, "d"); }
export function regexGlobal(this: unknown) { return regexFlag(this, "g"); }
export function regexIgnoreCase(this: unknown) { return regexFlag(this, "i"); }
export function regexMultiline(this: unknown) { return regexFlag(this, "m"); }
export function regexDotAll(this: unknown) { return regexFlag(this, "s"); }
export function regexUnicode(this: unknown) { return regexFlag(this, "u"); }
export function regexUnicodeSets(this: unknown) { return regexFlag(this, "v"); }
export function regexSticky(this: unknown) { return regexFlag(this, "y"); }
export function regexSource(this: unknown): string {
  if (!representedAs<RegExp>(this) && this === RegExp.prototype) return "(?:)";
  return regex_source(this);
}
export function regexToString(this: unknown): string {
  if (!isObject(this)) throw new TypeError("RegExp.prototype.toString requires an object receiver");
  return `/${this.source}/${this.flags}`;
}

export function stringMatch<T>(this: unknown, pattern: T) {
  const value = stringThis(this, "match");
  if (pattern instanceof RegExp) { return regex_match(value, pattern); }
  if (pattern === undefined) { return regex_exec(value, /(?:)/); }
  throw new TypeError("String.prototype.match requires a bounded RegExp");
}
export function stringSearch<T>(this: unknown, pattern: T): number {
  const value = stringThis(this, "search");
  if (pattern instanceof RegExp) { return regex_search(value, pattern); }
  if (pattern === undefined) { return 0; }
  throw new TypeError("String.prototype.search requires a bounded RegExp");
}

function limitSplit<T>(parts: T[], count: number): T[] {
  if (parts.length > count) { parts.length = count; }
  return parts;
}

export function split<S, L>(this: unknown, separator: S, limit: L) {
  const value = stringThis(this, "split");
  const count = numberOr(limit, 4294967295) >>> 0;
  if (separator === undefined) {
    return count === 0 ? [] : [value];
  }
  if (separator instanceof RegExp) {
    if (captureFree(separator)) {
      return limitSplit(regex_split_strings(value, separator), count);
    }
    return limitSplit(regex_split(value, separator), count);
  }
  return limitSplit(string_split(value, text(separator, [])), count);
}

function replaced<T, S, R>(receiver: T, search: S, replacement: R, all: boolean): string {
  const name = all ? "replaceAll" : "replace";
  const value = stringThis(receiver, name);
  if (search instanceof RegExp) {
    const global = regex_flags(search).includes("g");
    if (all && !global) {
      throw new TypeError("String.prototype.replaceAll called with a non-global RegExp argument");
    }
    if (typeof replacement !== "function") {
      return regex_replace(value, search, textOr(replacement, "undefined"));
    }
    if (global) { regex_set_last_index(search, 0); }
    let output = "";
    let end = 0;
    for (let start = 0; start <= value.length;) {
      const match = regex_exec_from(value, search, start);
      if (match === null) { break; }
      const at = match.index;
      const group = match.groups;
      const args: any[] = [];
      for (let i = 0; i < match.length; i++) { args.push(match[i]); }
      args.push(at, value);
      if (group !== undefined) { args.push(group); }
      output += value.slice(end, at) + text(replacement(...args), []);
      end = at + match[0].length;
      if (!global) { break; }
      start = end === at ? end + 1 : end;
    }
    return output + value.slice(end);
  }
  const pattern = textOr(search, "undefined");
  if (typeof replacement !== "function") {
    const template = textOr(replacement, "undefined");
    return all ? string_replace_all(value, pattern, template) : string_replace(value, pattern, template);
  }
  const positions: number[] = [];
  let position = value.indexOf(pattern);
  while (position !== -1) {
    positions.push(position);
    const next = position + Math.max(pattern.length, 1);
    if (!all || next > value.length) {
      break;
    }
    position = value.indexOf(pattern, next);
  }
  let result = "";
  let end = 0;
  for (const at of positions) {
    result += value.slice(end, at) + text(replacement(pattern, at, value), []);
    end = at + pattern.length;
  }
  return result + value.slice(end);
}

export function replace<S, R>(this: unknown, search: S, replacement: R): string { return replaced(this, search, replacement, false); }
export function replaceAll<S, R>(this: unknown, search: S, replacement: R): string { return replaced(this, search, replacement, true); }
