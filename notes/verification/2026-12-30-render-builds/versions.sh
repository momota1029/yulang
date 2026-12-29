# Apply only the measured production changes onto the common checkout.
set -euo pipefail
w=$(realpath -m "${1:?new directory}")
test ! -e "$w"
mkdir -p "$w/main2"
git archive 6dabce7411fdfd20e07397b6629914d87dc3942b | tar -xf - -C "$w/main2"
cp -a "$w/main2" "$w/full"
git diff --binary b4861bbffa^ b4861bbffa -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 7bbb38d76f^ 7bbb38d76f -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 03a66a1ac9^ 03a66a1ac9 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 92dac2e755^ 92dac2e755 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary da1019daaf^ da1019daaf -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 4253833a80^ 4253833a80 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary f768515a38^ f768515a38 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 424c3795d5^ 424c3795d5 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 1d614be806^ 1d614be806 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 6224ec5ca8^ 6224ec5ca8 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary db286e3d52^ db286e3d52 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 3c823eaeb7^ 3c823eaeb7 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 023a6f08e2^ 023a6f08e2 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 4c9b26b2ea^ 4c9b26b2ea -- crates lib | git -C "$w/full" apply --no-index
git diff --binary e703969e5c^ e703969e5c -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 326b34b249^ 326b34b249 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary f29a0d7460^ f29a0d7460 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 48d3f69ec6^ 48d3f69ec6 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary e2b8475541^ e2b8475541 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary a18cd48d1c^ a18cd48d1c -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 6b7c7976a6^ 6b7c7976a6 -- crates lib | git -C "$w/full" apply --no-index
printf '%s\n' "$w"
