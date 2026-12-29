# Given an absolute scratch directory with subdirectories of source,
# build each copy with common dependencies. Run this from the checkout.
set -euo pipefail
w=$(realpath "${1:?scratch directory}")
shift
export CARGO_TARGET_DIR="$w/target" CARGO_PROFILE_RELEASE_DEBUG=0
for name in "$@"; do
    cd "$w/$name"
    mkdir "$w/$name-plain"
    if [[ -e $CARGO_TARGET_DIR/release/libyu_core.rlib ]]; then
        cargo clean --offline --locked -p yu-core --profile release --target-dir "$CARGO_TARGET_DIR"
    fi
    cargo build --locked --offline --release -j2 -p yu-core --features syntax,pdf --lib --bin yuami
    cp "$w/target/release/"{libyu_core.rlib,yuami} "$w/$name-plain/"
    ln -s "$w/target/release/build" "$w/$name-plain/build"
    if [[ -d $w/target/release/deps ]]; then
        ln -s "$w/target/release/deps" "$w/$name-plain/deps"
    fi
done
