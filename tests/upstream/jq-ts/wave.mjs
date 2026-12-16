export function waveString(text) {
  return '"' + Array.from(text, ch => {
    if (ch === '"' || ch === "\\") return "\\" + ch
    const code = ch.codePointAt(0)
    return code < 32 || code === 127 ? "\\u{" + code.toString(16) + "}" : ch
  }).join("") + '"'
}

export function readWave(text) {
  if (!text.startsWith('"') || !text.endsWith('"')) throw new Error("Expected WAVE string")
  const escapes = {t: "\t", n: "\n", r: "\r", '"': '"', "'": "'", "\\": "\\"}
  return text.slice(1, -1).replace(/\\(?:u\{([\da-fA-F]+)\}|(.))/gu, (_, hex, ch) => {
    if (hex) return String.fromCodePoint(parseInt(hex, 16))
    if (Object.hasOwn(escapes, ch)) return escapes[ch]
    throw new Error("Unknown WAVE escape " + ch)
  })
}
