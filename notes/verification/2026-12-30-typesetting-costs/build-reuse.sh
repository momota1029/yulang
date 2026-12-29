set -eu
source_dir=$(cd "$(dirname "$0")";pwd)
src=$(realpath "$1/crates/yu-core")
lib=$(realpath "$2")
out=$(realpath "$3")
sed "s|@CORE@|$src|g" "$source_dir/reuse.rs.in" >"$out/driver.rs"
deps=()
for d in "$lib"/build/*/*/out "$lib/deps"; do [[ ! -d $d ]] || deps+=(-L "dependency=$d");done
for package in serde krilla hayro hypher roxmltree mimalloc serde_json sha2 qrcodegen png zune-jpeg rustybuzz unicode-script unicode-ident unicode-normalization zip yumark-editor http regex itoa tempfile smol_str biblatex rustc-hash num-bigint num-traits yu-syntax;do
 name=$(echo "$package" |tr '-' '_')
 set -- "$lib"/build/"$package"/*/out/lib"$name"-*.rlib "$lib"/deps/lib"$name"-*.rlib
 rlib=$(ls -t "$@" 2>/dev/null |head -1)
 if [[ $rlib ]];then deps+=(--extern "$name=$rlib");fi
done
export CARGO_MANIFEST_DIR="$src"
rustc -A dead_code --edition 2024 -O --cfg 'feature="pdf"' --cfg 'feature="syntax"' "$out/driver.rs" "${deps[@]}" --extern "yu_core=$lib/libyu_core.rlib" -o "$out/use-script"
