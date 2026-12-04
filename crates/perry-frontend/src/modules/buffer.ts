class Buffer extends Uint8Array {
    static from(values: unknown) {
        if (!Array.isArray(values) && !(values instanceof Uint8Array)) {
            throw new TypeError("Buffer.from expects an array or Uint8Array");
        }
        return new Buffer(values);
    }

    subarray(start = 0, end = this.length) {
        const bytes = new Uint8Array(this.buffer, this.byteOffset, this.byteLength);
        const view = bytes.subarray(start, end);
        return new Buffer(view.buffer, view.byteOffset, view.byteLength);
    }

    slice(start = 0, end = this.length) { return this.subarray(start, end); }
}

export { Buffer };
