#!/usr/bin/env bash
set -euo pipefail
# bash replay-historical-rust-pins.sh GIT_CHECKOUT_WITH_BOTH_REFS EXACT_C661_FIXTURES
[[ $# = 2 ]]
r=$(realpath "$1")
dot=$(realpath "$2")
d=$(cd "$(dirname "$0")" && pwd)
a=1258475ea30ce155b49846f96b4a588a854902c7
b=5000431825d0f1bb0aac32d4f765054f8a57eaa2
git -C "$r" merge-base --is-ancestor "$a" "$b"
for name in .cargo Cargo.toml Cargo.lock crates crates/yu-syntax rules rustfmt.toml; do
  x=$(git -C "$r" rev-parse "$a:$name")
  y=$(git -C "$r" rev-parse "$b:$name")
  test "$x" = "$y"
  printf 'SAME %s %s\n' "$name" "$x"
done
changes=$(git -C "$r" diff --name-only "$a" "$b")
test -n "$changes"
test -z "$(printf '%s\n' "$changes" | grep -v '^notes/' || true)"
printf 'NOTES-ONLY files=%s\n' "$(printf '%s\n' "$changes" | wc -l)"
while read -r sha rev source copy; do
  test "$(git -C "$r" rev-parse "$rev:$source")" = "$sha"
  test "$(git hash-object -- "$dot/$copy")" = "$sha"
  printf 'SAME historical input %s %s\n' "$copy" "$sha"
done < "$d/historical-fixtures.sha"
p=notes/design/supervisor-audit-2026-12-06-c651/probes/Parser.rs
fp=crates/yu-syntax/src/full_parse.rs
test "$(git -C "$r" rev-parse "$b:$p")" = fffafb69b5dbfe49f69bd82a5752884c82d3decc
test "$(git -C "$r" rev-parse "$b:$fp")" = e6573b9469b45c38c7d802d012520ec8bbf9c90b
printf '%s\n' 'PASS fixed historical coarse audit probe and checked-recovery adapter source' \
  'Scope: historical Rust evidence carried over at identical code and input identities; no new Rust execution or direct-root range attestation.'
