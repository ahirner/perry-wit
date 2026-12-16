import { z } from "zod";

export async function check(x) {
  const schema = z.object({
    id: z.union([z.number(), z.literal("guest").transform(() => -1)]),
    nickname: z.literal("am").optional(),
  }).refine(obj => obj.id !== 0, "zero")
    .refine(async obj => obj.id !== -2, "banned");
  const result = await schema.safeParseAsync(JSON.parse(x));
  if (result.success) return JSON.stringify(result.data) ?? "undefined";
  const issue = result.error.issues[0];
  return issue.code + ":" + issue.path.join(".") + ":" + issue.message;
}
