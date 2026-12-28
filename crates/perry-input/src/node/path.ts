// Copyright Joyent, Inc. and other Node contributors.
//
// Permission is hereby granted, free of charge, to any person obtaining a
// copy of this software and associated documentation files (the
// "Software"), to deal in the Software without restriction, including
// without limitation the rights to use, copy, modify, merge, publish,
// distribute, sublicense, and/or sell copies of the Software, and to permit
// persons to whom the Software is furnished to do so, subject to the
// following conditions:
//
// The above copyright notice and this permission notice shall be included
// in all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS
// OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
// MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN
// NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
// DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
// OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
// USE OR OTHER DEALINGS IN THE SOFTWARE.

// `node:path` for POSIX paths. `resolve` and `relative` need the working directory and are not
// provided, nor are `win32`, `posix` and `matchesGlob`; importing any of them is a compile error.

export const sep = "/";
export const delimiter = ":";

/** Collapse `.`, `..` and repeated separators; an absolute path never rises above `/`. */
export function normalize(path: string): string {
  if (path.length === 0) {
    return ".";
  }
  const absolute = path.startsWith("/");
  const segments: string[] = [];
  for (const segment of path.split("/")) {
    if (segment === "" || segment === ".") {
      continue;
    }
    if (segment !== "..") {
      segments.push(segment);
    } else if (segments.length > 0 && segments[segments.length - 1] !== "..") {
      segments.pop();
    } else if (!absolute) {
      segments.push("..");
    }
  }
  let normalized = segments.join("/");
  if (normalized.length === 0 && !absolute) {
    normalized = ".";
  }
  if (normalized.length > 0 && path.endsWith("/")) {
    normalized += "/";
  }
  return absolute ? "/" + normalized : normalized;
}

export function join(...paths: string[]): string {
  let joined = "";
  for (const path of paths) {
    if (path.length > 0) {
      joined = joined.length === 0 ? path : joined + "/" + path;
    }
  }
  return joined.length === 0 ? "." : normalize(joined);
}

export function isAbsolute(path: string): boolean {
  return path.startsWith("/");
}

/** The last segment, ignoring trailing separators. */
function lastSegment(path: string): [number, number] {
  let end = path.length;
  while (end > 0 && path[end - 1] === "/") {
    end--;
  }
  let start = end;
  while (start > 0 && path[start - 1] !== "/") {
    start--;
  }
  return [start, end];
}

export function basename(path: string, suffix?: string): string {
  const [start, end] = lastSegment(path);
  const name = path.slice(start, end);
  if (suffix === undefined || suffix.length === 0 || suffix.length > path.length) {
    return name;
  }
  if (suffix === path) {
    return "";
  }
  if (name.length > suffix.length && name.endsWith(suffix)) {
    return name.slice(0, name.length - suffix.length);
  }
  // Node compares the suffix from the end; when the name runs out first, it keeps the trailing
  // separators.
  if (suffix.length > name.length && suffix.endsWith(name)) {
    return path.slice(start);
  }
  return name;
}

export function dirname(path: string): string {
  if (path.length === 0) {
    return ".";
  }
  const rooted = path.startsWith("/");
  let end = -1;
  let named = false;
  for (let i = path.length - 1; i >= 1; i--) {
    if (path[i] !== "/") {
      named = true;
    } else if (named) {
      end = i;
      break;
    }
  }
  if (end === -1) {
    return rooted ? "/" : ".";
  }
  // Node keeps a leading `//` as written.
  if (rooted && end === 1) {
    return "//";
  }
  return path.slice(0, end);
}

export function extname(path: string): string {
  const [start, end] = lastSegment(path);
  const name = path.slice(start, end);
  const dot = name.lastIndexOf(".");
  return dot <= 0 || name === ".." ? "" : name.slice(dot);
}

export interface ParsedPath {
  root: string;
  dir: string;
  base: string;
  ext: string;
  name: string;
}

/** Node's scan, whose split of a last segment differs from `extname` for `/..`. */
export function parse(path: string): ParsedPath {
  const parsed: ParsedPath = { root: "", dir: "", base: "", ext: "", name: "" };
  if (path.length === 0) {
    return parsed;
  }
  const absolute = path.startsWith("/");
  if (absolute) {
    parsed.root = "/";
  }
  let startDot = -1;
  let startPart = 0;
  let end = -1;
  let matchedSlash = true;
  // 0 before a dot is seen, 1 after a second dot, -1 after another character follows a dot.
  let preDotState = 0;
  for (let i = path.length - 1; i >= (absolute ? 1 : 0); i--) {
    const char = path[i];
    if (char === "/") {
      if (!matchedSlash) {
        startPart = i + 1;
        break;
      }
      continue;
    }
    if (end === -1) {
      matchedSlash = false;
      end = i + 1;
    }
    if (char === ".") {
      if (startDot === -1) {
        startDot = i;
      } else if (preDotState !== 1) {
        preDotState = 1;
      }
    } else if (startDot !== -1) {
      preDotState = -1;
    }
  }
  if (end !== -1) {
    const start = startPart === 0 && absolute ? 1 : startPart;
    parsed.base = path.slice(start, end);
    if (
      startDot === -1 ||
      preDotState === 0 ||
      (preDotState === 1 && startDot === end - 1 && startDot === startPart + 1)
    ) {
      parsed.name = parsed.base;
    } else {
      parsed.name = path.slice(start, startDot);
      parsed.ext = path.slice(startDot, end);
    }
  }
  if (startPart > 0) {
    parsed.dir = path.slice(0, startPart - 1);
  } else if (absolute) {
    parsed.dir = "/";
  }
  return parsed;
}

export interface FormatInputPathObject {
  root?: string;
  dir?: string;
  base?: string;
  ext?: string;
  name?: string;
}

export function format(pathObject: FormatInputPathObject): string {
  const dir = pathObject.dir || pathObject.root;
  const ext = pathObject.ext ? (pathObject.ext.startsWith(".") ? "" : ".") + pathObject.ext : "";
  const base = pathObject.base || (pathObject.name || "") + ext;
  if (!dir) {
    return base;
  }
  return dir === pathObject.root ? dir + base : dir + "/" + base;
}

/** POSIX paths have no namespace prefix. */
export function toNamespacedPath(path: string): string {
  return path;
}

/** The module object of `import path from "node:path"`. */
export default {
  sep,
  delimiter,
  normalize,
  join,
  isAbsolute,
  basename,
  dirname,
  extname,
  parse,
  format,
  toNamespacedPath,
};
