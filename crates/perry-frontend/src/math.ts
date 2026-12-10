// Detached Math methods share a function identity across source modules.
import { math_hypot } from "perry:runtime";

export function abs(x: number): number { return Math.abs(x); }
export function acos(x: number): number { return Math.acos(x); }
export function acosh(x: number): number { return Math.acosh(x); }
export function asin(x: number): number { return Math.asin(x); }
export function asinh(x: number): number { return Math.asinh(x); }
export function atan(x: number): number { return Math.atan(x); }
export function atanh(x: number): number { return Math.atanh(x); }
export function cbrt(x: number): number { return Math.cbrt(x); }
export function ceil(x: number): number { return Math.ceil(x); }
export function clz32(x: number): number { return Math.clz32(x); }
export function cos(x: number): number { return Math.cos(x); }
export function cosh(x: number): number { return Math.cosh(x); }
export function exp(x: number): number { return Math.exp(x); }
export function expm1(x: number): number { return Math.expm1(x); }
export function f16round(x: number): number { return Math.f16round(x); }
export function floor(x: number): number { return Math.floor(x); }
export function fround(x: number): number { return Math.fround(x); }
export function log(x: number): number { return Math.log(x); }
export function log10(x: number): number { return Math.log10(x); }
export function log1p(x: number): number { return Math.log1p(x); }
export function log2(x: number): number { return Math.log2(x); }
export function round(x: number): number { return Math.round(x); }
export function sign(x: number): number { return Math.sign(x); }
export function sin(x: number): number { return Math.sin(x); }
export function sinh(x: number): number { return Math.sinh(x); }
export function sqrt(x: number): number { return Math.sqrt(x); }
export function tan(x: number): number { return Math.tan(x); }
export function tanh(x: number): number { return Math.tanh(x); }
export function trunc(x: number): number { return Math.trunc(x); }
export function atan2(x: number, y: number): number { return Math.atan2(x, y); }
export function imul(x: number, y: number): number { return Math.imul(x, y); }
export function pow(x: number, y: number): number { return Math.pow(x, y); }
export function random(): number { return Math.random(); }
export function min(...values: number[]): number { return Math.min(...values); }
export function max(...values: number[]): number { return Math.max(...values); }
export function hypot(...values: number[]): number { return math_hypot(values); }
