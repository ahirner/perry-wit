{ pkgs, wasmtimeCli, wasiP3Wit, nodejs }:
let
  revision = "7399c2a2eb357cbe2a048479373c5e45761c96a0";
  source = pkgs.fetchFromGitHub {
    owner = "gabrielbryk";
    repo = "jq-ts";
    rev = revision;
    hash = "sha256-ldtfTqWbVBxD/S3xmVckqCWvwPwS/ci2GXO2sNGHVBA=";
  };
  drivers = pkgs.runCommandCC "jq-ts-benchmark-drivers" {
    nativeBuildInputs = [ pkgs.typescript pkgs.pkg-config ];
    buildInputs = [ pkgs.jq.dev ];
  } ''
    mkdir -p "$out/js" "$out/wit"
    cd "$out"
    ln -s ${source} jq-ts
    cp ${./bench.ts} bench.ts
    cp ${./world.wit} wit/world.wit
    tsc --ignoreConfig --noCheck --target es2022 --module commonjs --rewriteRelativeImportExtensions \
      --rootDir . --outDir "$out/js" bench.ts
    cp ${./node.cjs} "$out/js/node.cjs"
    $CC -std=c11 -O2 ${./native.c} $(pkg-config --cflags --libs libjq) -o "$out/native"
  '';
in
pkgs.writeShellApplication {
  name = "bench-jq-ts";
  runtimeInputs = [ nodejs wasmtimeCli pkgs.jq ];
  runtimeEnv.WASI_WIT_PATH = wasiP3Wit;
  text = ''
    exec node ${../.}/bench/run.mjs ${drivers} ${revision} "$@"
  '';
}
