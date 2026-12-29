# Apply only the measured production changes onto the common checkout.
set -euo pipefail
w=$(realpath -m "${1:?new directory}")
test ! -e "$w"
mkdir -p "$w/main2"
git archive 6dabce7411fdfd20e07397b6629914d87dc3942b | tar -xf - -C "$w/main2"
cp -a "$w/main2" "$w/full"
git diff --binary 0d5321c7a9^ 0d5321c7a9 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 1c5ef33e7d^ 1c5ef33e7d -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 3c8cd3ff75^ 3c8cd3ff75 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 6827e8c4bf^ 6827e8c4bf -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 793b31a8c7^ 793b31a8c7 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 6bfcb4c5de^ 6bfcb4c5de -- crates lib | git -C "$w/full" apply --no-index
git diff --binary df7abfb76b^ df7abfb76b -- crates lib | git -C "$w/full" apply --no-index
git diff --binary cd12a6de3e^ cd12a6de3e -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 4cf1325f73^ 4cf1325f73 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 284aefba53^ 284aefba53 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 150e717409^ 150e717409 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 51e8f5f914^ 51e8f5f914 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary af06a19160^ af06a19160 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 5f2018fb6f^ 5f2018fb6f -- crates lib | git -C "$w/full" apply --no-index
git diff --binary b39d29ac0d^ b39d29ac0d -- crates lib | git -C "$w/full" apply --no-index
git diff --binary d75f095e2e^ d75f095e2e -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 09e1787cc7^ 09e1787cc7 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 9bc20abd6b^ 9bc20abd6b -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 21dbaaee86^ 21dbaaee86 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary ec0c5c8149^ ec0c5c8149 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 8f07eb8ba1^ 8f07eb8ba1 -- crates lib | git -C "$w/full" apply --no-index
printf '%s\n' "$w"
