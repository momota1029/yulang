# Reproduce one comparison from a checkout containing the Git history.
set -euo pipefail
ulimit -s 65536
d=notes/verification/2026-12-28-name-lookup
v=notes/verification/2026-12-28-preview-metrics
p=notes/verification/2026-12-28-scheme-attempts
log=$(mktemp)
trap 'rm -f "$log"' EXIT
fields=16c8d9e858
preview=b4c000effe
base=2136446280
case ${1:?fields, preview or combined} in
    fields) start=$fields end=$fields ;;
    preview) start=$preview end=$preview ;;
    combined) start=$fields end=$preview base=f1d672af8d ;;
    *) exit 2 ;;
esac
bash "$d/measure.sh" "$end" compare "$base" "$start" | tee "$log"
w=$(awk '/^Workspace /{print $2;exit}' "$log")
test -s "$w/profile.jsonl"
bash "$p/check.sh" "$w"
if [[ $1 == preview ]]; then
    bash "$v/preview.sh" "$w"
    python3 -B "$v/summary_preview.py" "$w"
    bash "$v/edit.sh" "$w"
fi
if [[ $1 == combined ]]; then
    bash "$v/hair.sh" "$w"
fi
