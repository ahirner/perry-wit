import type { Request, Response } from "./handler-types/world";

const encoder = new TextEncoder();

export function handle(request: Request): Response {
  const path = request.pathWithQuery ?? "/";
  if (path === "/fail") throw new Error("handler failed");
  if (path === "/throw-object") {
    throw { message: "user object", toString() { return this.message; } };
  }
  if (path === "/bad-status") {
    return { status: 678, headers: [], body: new Uint8Array(0) };
  }
  if (path === "/bad-header") {
    return { status: 200, headers: [["bad name", encoder.encode("x")]], body: new Uint8Array(0) };
  }
  const scheme = request.scheme === null ? "none" : request.scheme.tag;
  const authority = request.authority ?? "none";
  return {
    status: 200,
    headers: [["content-type", encoder.encode("text/plain")]],
    body: encoder.encode(
      request.method.tag + " " + scheme + " " + authority + " " + path + " " +
        String(request.headers.length) + " " + String(request.body.length),
    ),
  };
}
