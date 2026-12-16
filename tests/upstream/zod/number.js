import { z } from "zod";

export async function check(x) {
  const result = z.number().safeParse(x === "" ? x : Number(x));
  return result.success ? String(result.data) : result.error.issues[0].code;
}
