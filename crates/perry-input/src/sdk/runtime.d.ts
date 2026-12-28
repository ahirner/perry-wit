// Supported runtime capabilities; Web APIs use the standard TypeScript libraries.
declare namespace NodeJS {
  interface ProcessEnv {
    readonly [key: string]: string | undefined;
  }
  interface WritableStream { write(chunk: Uint8Array | string): boolean; }
  interface Process {
    readonly stdout: WritableStream;
    readonly stderr: WritableStream;
    readonly env: ProcessEnv;
    readonly argv: readonly string[];
    cwd(): string;
    exitCode: number | undefined;
    exit(code?: number): never;
  }
}
declare var process: NodeJS.Process;

declare namespace Temporal {
  namespace Now {
    function instant(): Instant;
    function timeZoneId(): string;
    function plainDateISO(timeZone?: string): PlainDate;
    function plainDateTimeISO(timeZone?: string): PlainDateTime;
  }
  class Instant {
    private constructor();
    static from(text: string): Instant;
    static fromEpochMilliseconds(milliseconds: number): Instant;
    readonly epochMilliseconds: number;
    toJSON(): string;
    toString(): string;
  }
  class PlainDateTime {
    private constructor();
    static from(text: string): PlainDateTime;
    readonly year: number;
    readonly month: number;
    readonly day: number;
    readonly dayOfWeek: number;
    readonly hour: number;
    readonly minute: number;
    readonly second: number;
    readonly millisecond: number;
    readonly microsecond: number;
    readonly nanosecond: number;
    add(duration: { days: number }): PlainDateTime;
    toJSON(): string;
    toString(): string;
  }
  class PlainDate {
    private constructor();
    static from(text: string): PlainDate;
    readonly year: number;
    readonly month: number;
    readonly day: number;
    readonly dayOfWeek: number;
    add(duration: { days: number }): PlainDate;
    toJSON(): string;
    toString(): string;
  }
}

declare module "timers" {
  const handle: unique symbol;
  interface Timeout { readonly [handle]: true; }
  export function setTimeout<T extends unknown[]>(callback: (this: Timeout, ...args: T) => void, delay?: number, ...args: T): Timeout;
  export function setInterval<T extends unknown[]>(callback: (this: Timeout, ...args: T) => void, delay?: number, ...args: T): Timeout;
  export function setImmediate<T extends unknown[]>(callback: (this: Timeout, ...args: T) => void, ...args: T): Timeout;
  export function clearTimeout(handle?: Timeout): void;
  export function clearInterval(handle?: Timeout): void;
}
declare module "node:timers" { export * from "timers"; }

declare module "node:timers/promises" {
  export function setTimeout<T = void>(milliseconds?: number, value?: T, options?: {signal?: AbortSignal}): Promise<T>;
}

declare module "node:stream" {
  export class Writable {
    static toWeb(stream: NodeJS.WritableStream): WritableStream<Uint8Array>;
  }
}

declare module "fs" {
  export interface Stats {
    readonly size: number;
    readonly mtimeMs: number;
    isFile(): boolean;
    isDirectory(): boolean;
  }
}
declare module "node:fs" { export type { Stats } from "fs"; }

declare module "fs/promises" {
  import type { Stats } from "fs";
  export function readFile(path: string, encoding: "utf8" | "utf-8"): Promise<string>;
  export function readFile(path: string, encoding?: null): Promise<Uint8Array>;
  export function readFile(path: string, options: string | { encoding?: string | null; flag?: "r"; signal?: AbortSignal }): Promise<string | Uint8Array>;
  export function writeFile(path: string, data: string | Uint8Array, options?: string | { encoding?: string | null; flag?: "w"; signal?: AbortSignal } | null): Promise<void>;
  export function stat(path: string, options?: { bigint?: false; throwIfNoEntry?: true } | null): Promise<Stats>;
  export function mkdir(path: string): Promise<void>;
  export function unlink(path: string): Promise<void>;
  export function rmdir(path: string): Promise<void>;
  export function readdir(path: string, options?: string | { encoding?: string | null; recursive?: false; withFileTypes?: false } | null): Promise<string[]>;
  const fs: { readFile: typeof readFile; writeFile: typeof writeFile; stat: typeof stat; mkdir: typeof mkdir; unlink: typeof unlink; rmdir: typeof rmdir; readdir: typeof readdir };
  export default fs;
}

declare module "node:fs/promises" {
  export { readFile, writeFile, stat, mkdir, unlink, rmdir, readdir, default } from "fs/promises";
}

// Node modules compiled from TypeScript; a default import is the module object.
declare module "node:buffer" {
  type Source = string | Uint8Array | readonly number[];
  export interface Buffer extends Uint8Array<ArrayBuffer> {
    toString(encoding?: string, start?: number, end?: number): string;
    toJSON(): { type: "Buffer"; data: number[] };
    subarray(start?: number, end?: number): Buffer;
    slice(start?: number, end?: number): Buffer;
    fill(value: string | number | Uint8Array, offset?: number | string, end?: number | string, encoding?: string): this;
  }
  export const Buffer: {
    new (size: number): Buffer;
    new (value: Source, encoding?: string): Buffer;
    new (value: ArrayBuffer, byteOffset?: number, length?: number): Buffer;
    readonly prototype: Buffer;
    from(value: Source, encoding?: string): Buffer;
    from(value: ArrayBuffer, byteOffset?: number, length?: number): Buffer;
    alloc(size: number, fill?: string | number | Uint8Array, encoding?: string): Buffer;
    isBuffer(value: unknown): value is Buffer;
    byteLength(text: string, encoding?: string): number;
    isEncoding(encoding: unknown): boolean;
    concat(list: readonly Uint8Array[], totalLength?: number): Buffer;
    poolSize: number;
  };
  const buffer: { Buffer: typeof Buffer };
  export default buffer;
}
declare module "buffer" { export * from "node:buffer"; export { default } from "node:buffer"; }

declare module "node:path" {
  export interface ParsedPath { root: string; dir: string; base: string; ext: string; name: string }
  export interface FormatInputPathObject { root?: string; dir?: string; base?: string; ext?: string; name?: string }
  export const sep: "/";
  export const delimiter: ":";
  export function normalize(path: string): string;
  export function join(...paths: string[]): string;
  export function isAbsolute(path: string): boolean;
  export function basename(path: string, suffix?: string): string;
  export function dirname(path: string): string;
  export function extname(path: string): string;
  export function parse(path: string): ParsedPath;
  export function format(pathObject: FormatInputPathObject): string;
  export function toNamespacedPath(path: string): string;
  const path: {
    sep: typeof sep; delimiter: typeof delimiter; normalize: typeof normalize; join: typeof join;
    isAbsolute: typeof isAbsolute; basename: typeof basename; dirname: typeof dirname; extname: typeof extname;
    parse: typeof parse; format: typeof format; toNamespacedPath: typeof toNamespacedPath;
  };
  export default path;
}
declare module "path" { export * from "node:path"; export { default } from "node:path"; }

declare module "node:querystring" {
  import type { Buffer } from "node:buffer";
  type Value = string | number | bigint | boolean | null | undefined;
  export interface ParsedUrlQuery { [key: string]: string | string[] | undefined }
  export interface ParsedUrlQueryInput { [key: string]: Value | readonly Value[] }
  export interface ParseOptions { maxKeys?: number; decodeURIComponent?: (text: string) => string }
  export interface StringifyOptions { encodeURIComponent?: (text: string) => string }
  export function parse(text: string, sep?: string, eq?: string, options?: ParseOptions): ParsedUrlQuery;
  export function stringify(object?: ParsedUrlQueryInput, sep?: string, eq?: string, options?: StringifyOptions): string;
  export function escape(text: string): string;
  export function unescape(text: string, decodeSpaces?: boolean): string;
  export function unescapeBuffer(text: string, decodeSpaces?: boolean): Buffer;
  export const decode: typeof parse;
  export const encode: typeof stringify;
  const querystring: {
    parse: typeof parse; stringify: typeof stringify; escape: typeof escape; unescape: typeof unescape;
    unescapeBuffer: typeof unescapeBuffer; decode: typeof parse; encode: typeof stringify;
  };
  export default querystring;
}
declare module "querystring" { export * from "node:querystring"; export { default } from "node:querystring"; }

declare module "node:string_decoder" {
  export class StringDecoder {
    constructor(encoding?: string);
    readonly encoding: string;
    write(buffer: string | Uint8Array): string;
    end(buffer?: string | Uint8Array): string;
  }
  const stringDecoder: { StringDecoder: typeof StringDecoder };
  export default stringDecoder;
}
declare module "string_decoder" { export * from "node:string_decoder"; export { default } from "node:string_decoder"; }

// Event names are strings, and `once` takes neither an `EventTarget` nor a signal.
declare module "node:events" {
  type Listener = (...args: any[]) => unknown;
  type Emitter = EventEmitter | EventTarget;
  export class EventEmitter {
    constructor(options?: { captureRejections?: false } | null);
    static EventEmitter: typeof EventEmitter;
    static defaultMaxListeners: number;
    static getEventListeners(emitter: Emitter, type: string): Listener[];
    static getMaxListeners(emitter: Emitter): number;
    static setMaxListeners(n?: number, ...eventTargets: Emitter[]): void;
    static listenerCount(emitter: Emitter, type: string): number;
    static once(emitter: EventEmitter, name: string): Promise<unknown[]>;
    setMaxListeners(n: number): this;
    getMaxListeners(): number;
    emit(type: string, ...args: unknown[]): boolean;
    addListener(type: string, listener: Listener): this;
    on(type: string, listener: Listener): this;
    prependListener(type: string, listener: Listener): this;
    once(type: string, listener: Listener): this;
    prependOnceListener(type: string, listener: Listener): this;
    removeListener(type: string, listener: Listener): this;
    off(type: string, listener: Listener): this;
    removeAllListeners(type?: string): this;
    listeners(type: string): Listener[];
    listenerCount(type: string, listener?: Listener): number;
    eventNames(): string[];
  }
  export const getEventListeners: typeof EventEmitter.getEventListeners;
  export const getMaxListeners: typeof EventEmitter.getMaxListeners;
  export const setMaxListeners: typeof EventEmitter.setMaxListeners;
  export const listenerCount: typeof EventEmitter.listenerCount;
  export const once: typeof EventEmitter.once;
  export default EventEmitter;
}
declare module "events" { export * from "node:events"; export { default } from "node:events"; }

declare module "perry:types" {
  export type u8 = number;
  export type s8 = number;
  export type u16 = number;
  export type s16 = number;
  export type u32 = number;
  export type s32 = number;
  export type u64 = bigint;
  export type s64 = bigint;
}
