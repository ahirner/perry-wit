function utf8Prefix(bytes: Uint8Array): number {
    for (let i = bytes.length - 1; i >= 0 && bytes.length - i <= 3; i--) {
        const byte = bytes[i]!;
        if ((byte & 0xc0) === 0x80) continue;
        const width = (byte & 0xe0) === 0xc0 ? 2 : (byte & 0xf0) === 0xe0 ? 3 : (byte & 0xf8) === 0xf0 ? 4 : 1;
        if (width > bytes.length - i) return i;
        break;
    }
    return bytes.length;
}

export class StringDecoder {
    private decoder = new TextDecoder("utf-8", { ignoreBOM: true });
    private pending = new Uint8Array(0);
    readonly encoding: string;

    constructor(encoding: string = "utf8") {
        const name = encoding.toLowerCase();
        if (name === "utf8" || name === "utf-8") this.encoding = "utf8";
        else if (name === "base64" || name === "base64url") this.encoding = name;
        else throw new TypeError("Unsupported StringDecoder encoding: " + encoding);
    }

    write(bytes: Uint8Array): string {
        const input = new Uint8Array(bytes.buffer, bytes.byteOffset, bytes.byteLength);
        let joined = input;
        if (this.pending.length > 0) {
            joined = new Uint8Array(this.pending.length + input.length);
            joined.set(this.pending);
            joined.set(input, this.pending.length);
        }
        const end = this.encoding === "utf8" ? utf8Prefix(joined) : joined.length - joined.length % 3;
        this.pending = new Uint8Array(joined.subarray(end));
        return this.encode(joined.subarray(0, end));
    }

    end(bytes: Uint8Array = new Uint8Array(0)): string {
        const prefix = this.write(bytes);
        const tail = this.encode(this.pending);
        this.pending = new Uint8Array(0);
        return prefix + tail;
    }

    private encode(bytes: Uint8Array): string {
        if (this.encoding === "utf8") return this.decoder.decode(bytes);
        if (this.encoding === "base64url") return bytes.toBase64({ alphabet: "base64url", omitPadding: true });
        return bytes.toBase64();
    }
}

const stringDecoder = { StringDecoder };
export { stringDecoder as default };
