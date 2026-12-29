# Same inputs and release settings as column-scans/build.sh, with JIT.
set -euo pipefail
ulimit -s 65536
w=$(realpath "${1:?workspace}")
shift
export CARGO_TARGET_DIR="$w/target" CARGO_PROFILE_RELEASE_DEBUG=0
test -f "$w/control/crates/yu-core/Cargo.toml"
for name in "$@"; do
    cd "$w/$name"
    mkdir "$w/$name-jit"
    cargo clean --offline --locked -p yu-core --profile release
    cargo build --offline --locked --release -j1 -p yu-core --features syntax,pdf,jit --lib --bin yuami
    cp "$w/target/release/"{libyu_core.rlib,yuami} "$w/$name-jit/"
    ln -s "$w/target/release/build" "$w/$name-jit/build"
    ln -s "$w/target/release/deps" "$w/$name-jit/deps"
done
