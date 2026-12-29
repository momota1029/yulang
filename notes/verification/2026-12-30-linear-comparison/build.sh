set -euo pipefail
from=$(cd "$(dirname "$0")" && pwd)
if [[ $# -gt 1 ]]; then from=$(realpath "$2"); fi
mkdir -p "$1"
cd "$1"
gcc -std=c17 -Wall -Wextra -Werror -O3 "$from/linear.c" -o linear-c
rustc --edition 2024 -O "$from/linear.rs" -o linear-rs
cp "$from/linear.ml" .
"$OCAMLOPT" -O3 -I +unix unix.cmxa linear.ml -o linear-ml
