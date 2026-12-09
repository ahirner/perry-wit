declare function regex_split(text: string, regex: RegExp): (string | undefined)[];
declare function regex_replace(text: string, regex: RegExp, replacement: string): string;
declare function regex_exec_from(text: string, regex: RegExp, start: number): (string | undefined)[] | null;
declare function regex_set_last_index(regex: RegExp, value: number): void;
declare function regex_index(match: (string | undefined)[]): number;
declare function regex_groups(match: (string | undefined)[]): any;
declare function regex_test(text: string, regex: RegExp): boolean;
declare function regex_exec(text: string, regex: RegExp): (string | undefined)[] | null;
declare function regex_match(text: string, regex: RegExp): (string | undefined)[] | null;
declare function regex_search(text: string, regex: RegExp): number;
declare function regex_flags(regex: RegExp): string;
declare function regex_source(regex: RegExp): string;

declare function regex_input(match: (string | undefined)[]): string;
declare function regex_last_index(regex: RegExp): number;
declare function captureFree<T>(pattern: T): boolean;
declare function regex_split_strings(text: string, regex: RegExp): string[];

export function regexLastIndex(this: unknown): number { return regex_last_index(this); }
export function matchIndex(this: unknown): number { return regex_index(this); }
export function matchInput(this: unknown): string { return regex_input(this); }
export function matchGroups(this: unknown) { return regex_groups(this); }

export function regexTest<T>(this: unknown, value: T): boolean {
  return regex_test(textOr(value, "undefined"), this);
}
export function regexExec<T>(this: unknown, value: T) {
  return regex_exec(textOr(value, "undefined"), this);
}
export function regexFlags(this: unknown): string { return regex_flags(this); }
export function regexSource(this: unknown): string { return regex_source(this); }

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

export function split<S, L>(this: unknown, separator: S, limit: L) {
  const value = stringThis(this, "split");
  const count = numberOr(limit, 4294967295) >>> 0;
  if (separator === undefined) {
    return count === 0 ? [] : [value];
  }
  if (separator instanceof RegExp) {
    if (captureFree(separator)) {
      const parts = regex_split_strings(value, separator);
      return parts.length > count ? parts.slice(0, count) : parts;
    }
    const parts = regex_split(value, separator);
    return parts.length > count ? parts.slice(0, count) : parts;
  }
  const parts = string_split(value, text(separator, []));
  return parts.length > count ? parts.slice(0, count) : parts;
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
      const at = regex_index(match);
      const group = regex_groups(match);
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
