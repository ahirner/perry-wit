// Detached Math methods share a function identity across source modules.
import { math_hypot } from "perry:runtime";

export function abs(x: any): number { return Math.abs(+x); }
export function acos(x: any): number { return Math.acos(+x); }
export function acosh(x: any): number { return Math.acosh(+x); }
export function asin(x: any): number { return Math.asin(+x); }
export function asinh(x: any): number { return Math.asinh(+x); }
export function atan(x: any): number { return Math.atan(+x); }
export function atanh(x: any): number { return Math.atanh(+x); }
export function cbrt(x: any): number { return Math.cbrt(+x); }
export function ceil(x: any): number { return Math.ceil(+x); }
export function clz32(x: any): number { return Math.clz32(+x); }
export function cos(x: any): number { return Math.cos(+x); }
export function cosh(x: any): number { return Math.cosh(+x); }
export function exp(x: any): number { return Math.exp(+x); }
export function expm1(x: any): number { return Math.expm1(+x); }
export function f16round(x: any): number { return Math.f16round(+x); }
export function floor(x: any): number { return Math.floor(+x); }
export function fround(x: any): number { return Math.fround(+x); }
export function log(x: any): number { return Math.log(+x); }
export function log10(x: any): number { return Math.log10(+x); }
export function log1p(x: any): number { return Math.log1p(+x); }
export function log2(x: any): number { return Math.log2(+x); }
export function round(x: any): number { return Math.round(+x); }
export function sign(x: any): number { return Math.sign(+x); }
export function sin(x: any): number { return Math.sin(+x); }
export function sinh(x: any): number { return Math.sinh(+x); }
export function sqrt(x: any): number { return Math.sqrt(+x); }
export function tan(x: any): number { return Math.tan(+x); }
export function tanh(x: any): number { return Math.tanh(+x); }
export function trunc(x: any): number { return Math.trunc(+x); }
export function atan2(x: any, y: any): number { return Math.atan2(+x, +y); }
export function imul(x: any, y: any): number { return Math.imul(+x, +y); }
export function pow(x: any, y: any): number { return Math.pow(+x, +y); }
export function random(): number { return Math.random(); }
function numbers(count: number, x: any, y: any, rest: any[]): number[] {
  const values: number[] = [];
  if (count > 0) values.push(+x);
  if (count > 1) values.push(+y);
  for (const value of rest) values.push(+value);
  return values;
}
export function min(x: any, y: any, ...rest: any[]): number { return Math.min(...numbers(arguments.length, x, y, rest)); }
export function max(x: any, y: any, ...rest: any[]): number { return Math.max(...numbers(arguments.length, x, y, rest)); }
export function hypot(x: any, y: any, ...rest: any[]): number { return math_hypot(numbers(arguments.length, x, y, rest)); }
