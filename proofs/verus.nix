{ pkgs }:
let
  inherit (pkgs) stdenv lib;
  version = "0.2026.12.13.c2ee748";
  rust = pkgs.rust-bin.stable."1.100.1".minimal;
  archive = {
    aarch64-darwin = {
      target = "arm64-macos";
      sha256 = "cd4dadc450ecead8bc9b52a7e14f8da43d9d38d4fc57f157a23fc06a08afa6e3";
    };
    x86_64-darwin = {
      target = "x86-macos";
      sha256 = "70042d176161d91590d1fc5ba785dcc510ae02ffeec040948108c99a96d2c4ef";
    };
    aarch64-linux = {
      target = "arm64-linux";
      sha256 = "5911851bd2a2083bf4072359f14d06c57f92c31ab17237f6e75506f3d4dfc5ac";
    };
    x86_64-linux = {
      target = "x86-linux";
      sha256 = "89abcab3d7c28414c3f6b8a438e67a5d1f45d4432e67a6f565130be60d76e865";
    };
  }.${stdenv.hostPlatform.system};
  name = "verus-${version}-${archive.target}.zip";
  # Let the Darwin linker load its own LLVM when rust_verify invokes it.
  loader = if stdenv.hostPlatform.isDarwin then "DYLD_FALLBACK_LIBRARY_PATH" else "LD_LIBRARY_PATH";
in stdenv.mkDerivation {
  pname = "perry-verus";
  inherit version;
  src = pkgs.fetchurl {
    inherit (archive) sha256;
    url = "https://github.com/verus-lang/verus/releases/download/release/${version}/${name}";
  };

  nativeBuildInputs = [ pkgs.unzip pkgs.makeWrapper ]
    ++ lib.optional stdenv.hostPlatform.isLinux pkgs.autoPatchelfHook;
  buildInputs = [ rust ] ++ lib.optional stdenv.hostPlatform.isLinux stdenv.cc.cc.lib;
  dontStrip = true;

  installPhase = ''
    mkdir -p "$out/bin" "$out/libexec"
    cp rust_verify z3 lib*.rlib lib*${stdenv.hostPlatform.extensions.sharedLibrary} vstd.vir version.json "$out/libexec"
    chmod +x "$out/libexec/"{rust_verify,z3}
    makeWrapper "$out/libexec/rust_verify" "$out/bin/rust_verify" \
      --set VERUS_Z3_PATH "$out/libexec/z3" \
      --set ${loader} "${rust}/lib" \
      --add-flags "--sysroot ${rust}"
  '';

  doInstallCheck = true;
  installCheckPhase = ''
    "$out/libexec/z3" --version | grep -F 'Z3 version 4.16.0 '
    "$out/bin/rust_verify" --version | grep -F '${version}'
  '';
}
