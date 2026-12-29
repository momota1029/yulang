# Apply only the measured production changes onto the common checkout.
set -euo pipefail
w=$(realpath -m "${1:?new directory}")
test ! -e "$w"
mkdir -p "$w/main2"
git archive 6dabce7411fdfd20e07397b6629914d87dc3942b | tar -xf - -C "$w/main2"
cp -a "$w/main2" "$w/full"
git diff --binary 9f3649e94c^ 9f3649e94c -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 0aa2ab359d^ 0aa2ab359d -- crates lib | git -C "$w/full" apply --no-index
git diff --binary eb1e8811f9^ eb1e8811f9 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 7e36aaa6d3^ 7e36aaa6d3 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 83961f6585^ 83961f6585 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 8556a350df^ 8556a350df -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 22fab0429f^ 22fab0429f -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 15ab52319e^ 15ab52319e -- crates lib | git -C "$w/full" apply --no-index
git diff --binary bb036691da^ bb036691da -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 60928ed40e^ 60928ed40e -- crates lib | git -C "$w/full" apply --no-index
git diff --binary b0cf9e2d81^ b0cf9e2d81 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 8a8d72072f^ 8a8d72072f -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 8c3c3ae995^ 8c3c3ae995 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 9c25e046a8^ 9c25e046a8 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 27a14b8fd2^ 27a14b8fd2 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 9e238e44e8^ 9e238e44e8 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 50e18755a2^ 50e18755a2 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 4dd15c081f^ 4dd15c081f -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 71e393e62d^ 71e393e62d -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 7987067e76^ 7987067e76 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary e3f1a3c954^ e3f1a3c954 -- crates lib | git -C "$w/full" apply --no-index
printf '%s\n' "$w"
