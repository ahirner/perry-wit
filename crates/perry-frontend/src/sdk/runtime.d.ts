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

declare module "node:buffer" {
  export interface Buffer extends Uint8Array<ArrayBuffer> {
    subarray(start?: number, end?: number): Buffer;
    slice(start?: number, end?: number): Buffer;
  }
  export const Buffer: {
    readonly prototype: Buffer;
    from(bytes: readonly number[] | Uint8Array): Buffer;
    [Symbol.hasInstance](value: unknown): value is Buffer;
  };
}
declare module "buffer" { export * from "node:buffer"; }

declare module "node:string_decoder" {
  export class StringDecoder {
    readonly encoding: string;
    constructor(encoding?: "utf8" | "utf-8" | "base64" | "base64url");
    write(bytes: Uint8Array): string;
    end(bytes?: Uint8Array): string;
  }
  const stringDecoder: { StringDecoder: typeof StringDecoder };
  export default stringDecoder;
}
declare module "string_decoder" { export { default, StringDecoder } from "node:string_decoder"; }

declare module "node:events" {
  type EventName = string | symbol;
  type Listener = (this: EventEmitter, ...args: any[]) => void;
  export class EventEmitter {
    static defaultMaxListeners: number;
    static listenerCount(emitter: EventEmitter, name: EventName): number;
    on(name: EventName, listener: Listener): this;
    addListener(name: EventName, listener: Listener): this;
    prependListener(name: EventName, listener: Listener): this;
    once(name: EventName, listener: Listener): this;
    prependOnceListener(name: EventName, listener: Listener): this;
    off(name: EventName, listener: Listener): this;
    removeListener(name: EventName, listener: Listener): this;
    removeAllListeners(name?: EventName): this;
    emit(name: EventName, ...args: any[]): boolean;
    listeners(name: EventName): Listener[];
    listenerCount(name: EventName, listener?: Listener): number;
    eventNames(): EventName[];
    getMaxListeners(): number;
    setMaxListeners(limit: number): this;
  }
  export { EventEmitter as default };
  export function listenerCount(emitter: EventEmitter, name: EventName): number;
  export function getEventListeners(target: EventEmitter | EventTarget, name: EventName): Function[];
  export function getMaxListeners(target: EventEmitter | EventTarget): number;
  export function setMaxListeners(limit?: number, ...targets: (EventEmitter | EventTarget)[]): void;
  export function once(target: EventEmitter | EventTarget, name: EventName): Promise<any[]>;
}
declare module "events" { export { default } from "node:events"; export * from "node:events"; }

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
