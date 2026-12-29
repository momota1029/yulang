# Use the shared set of Cargo dependencies with private yu-core release profiles.
set -euo pipefail
ulimit -s 65536
w=$(realpath "${1:?workspace}")
shift
export CARGO_TARGET_DIR="$w/target" CARGO_PROFILE_RELEASE_DEBUG=0
test -f "$w/control/crates/yu-core/Cargo.toml"
for name in "$@";do
    cd "$w/$name"
    mkdir "$w/$name-rlib"
    cargo clean --offline --locked -p yu-core --profile release
    cargo build --offline --locked --release -j3 -p yu-core --features syntax,pdf --lib --bin yuami
    cp "$w/target/release/"{libyu_core.rlib,yuami} "$w/$name-rlib/"
    ln -s "$w/target/release/build" "$w/$name-rlib/build"
    if [[ -d "$w/target/release/deps" ]]; then
        ln -s "$w/target/release/deps" "$w/$name-rlib/deps"
    fi
done
