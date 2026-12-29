# Apply only the measured production changes onto the common checkout.
set -euo pipefail
w=$(realpath -m "${1:?new directory}")
test ! -e "$w"
mkdir -p "$w/main2"
git archive 8ed5a6091694b559c2bddaa0f0ce93a44b7bbbb6 | tar -xf - -C "$w/main2"
cp -a "$w/main2" "$w/full"
git diff --binary a3f19d3792^ a3f19d3792 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary b3e5a57148^ b3e5a57148 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary d282aa1020^ d282aa1020 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 63bd583d4b^ 63bd583d4b -- crates lib | git -C "$w/full" apply --no-index
git diff --binary a4516f2409^ a4516f2409 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 3233f2dcf9^ 3233f2dcf9 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 633a78d408^ 633a78d408 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary aeff75aaa9^ aeff75aaa9 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 9d6564d405^ 9d6564d405 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary ca5fea17d4^ ca5fea17d4 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 134eae7ba5^ 134eae7ba5 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 5a5036a2fe^ 5a5036a2fe -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 3a0282b85d^ 3a0282b85d -- crates lib | git -C "$w/full" apply --no-index
git diff --binary bfa05f034d^ bfa05f034d -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 75b0d76ddf^ 75b0d76ddf -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 7af632059e^ 7af632059e -- crates lib | git -C "$w/full" apply --no-index
git diff --binary f019f1b764^ f019f1b764 -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 910951f39a^ 910951f39a -- crates lib | git -C "$w/full" apply --no-index
git diff --binary 86a8c576d9^ 86a8c576d9 -- crates lib | git -C "$w/full" apply --no-index
printf '%s\n' "$w"
