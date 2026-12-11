{ pkgs, perryWitBin, wasmtimeCli, wasiP3Wit, nodejs }:
let
  revision = "7399c2a2eb357cbe2a048479373c5e45761c96a0";
  source = pkgs.fetchFromGitHub {
    owner = "gabrielbryk";
    repo = "jq-ts";
    rev = revision;
    hash = "sha256-ldtfTqWbVBxD/S3xmVckqCWvwPwS/ci2GXO2sNGHVBA=";
  };
  drivers = pkgs.runCommandCC "jq-ts-benchmark-drivers" {
    nativeBuildInputs = [ perryWitBin pkgs.typescript pkgs.pkg-config ];
    buildInputs = [ pkgs.jq.dev ];
    WASI_WIT_PATH = wasiP3Wit;
  } ''
    mkdir -p "$out/js" wit
    ln -s ${source} jq-ts
    cp ${./bench.ts} bench.ts
    cp ${./world.wit} wit/world.wit
    perry-wit bench.ts --wit wit -o "$out/bench.wasm"
    tsc --ignoreConfig --noCheck --target es2022 --module commonjs --rewriteRelativeImportExtensions \
      --rootDir . --outDir "$out/js" bench.ts
    cp ${./node.cjs} "$out/js/node.cjs"
    $CC -std=c11 -O2 ${./native.c} $(pkg-config --cflags --libs libjq) -o "$out/native"
  '';
in
pkgs.writeShellApplication {
  name = "bench-jq-ts";
  runtimeInputs = [ nodejs wasmtimeCli pkgs.jq ];
  text = ''
    exec node ${../.}/bench/run.mjs ${drivers} ${source} ${revision}
  '';
}
