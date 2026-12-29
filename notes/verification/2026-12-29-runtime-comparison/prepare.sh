# Compile only copies of the supplied comparison programs.
set -euo pipefail
input=$(realpath "${1:?input directory}")
work=${2:?new working directory}
mkdir "$work"
cd "$work"
mkdir yu
for suffix in c ml js lua py rb; do
    cp "$input/b.$suffix" .
done
for key in fib tak collatz sieve mandel msort trees words strings queens state exit nondet; do
    cp "$input/yu/$key.yu" yu/
done
sha256sum b.* yu/*.yu > inputs.sha256
"${CC:-gcc}" -O3 -ffp-contract=off b.c -o b_c
"${OCAMLOPT:-ocamlopt}" -O3 -I +unix unix.cmxa b.ml -o b_ml
