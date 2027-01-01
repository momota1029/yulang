#!/usr/bin/env bash
# Rebuild measured trees from revisions on main. The original IDs are
# labels only. The first two candidates predate the parser changes.
set -euo pipefail
base=9b69aad6776b124046400623e700f17730c4ac3d
published=9e9dfb4fbb23c8fb73979128ff00c416e0e31fd4
case ${1:?measured revision} in
    e4eb309ad3120c8bd52a3f074d3d928321626818) base=64f279604f82a7f81ec1f69497aac1e8093f54ab mapped=06fd35e03b49c2428a322d6dd664156b9a0b2448 expected=d8a77c2d11d7fcd4b6865488a60f0d64c24314a1 ;;
    be66c1df9d71f82acf595d1fcf61eaec5d991666) base=64f279604f82a7f81ec1f69497aac1e8093f54ab mapped=583905cb1b56ce76d56dd2571d3fee566eb307d6 expected=4b13d8261fb40186db4ef2431e448f01ed29fa73 ;;
    a09b2688d6033f18f9616cd71045a7c80162482e) mapped=9882dc28b3f84fe4fefc9ba3b4ab84b726cc87d1 expected=20809f6283ce08f9082eebebdd694810973f33ba ;;
    ab2d09c4256358bc385ceb83d02b8754d14439c2) mapped=3541cd6beaaa5433ec6903c1eeb6a7895d86fe6c expected=2685f71c441df4befb2d80f12c07f30ba4b197d0 ;;
    3179df1c732a65076155407a1c335e52b97f97f1) mapped=864dd037eef539a6f1e26c58b1a4ffa0c0c109b8 expected=00319c54ff5049cf38dac4c85fcc348d293eee17 ;;
    2b05523c83b4051fde60abff61817264fe417861) mapped=b110e06f17808d3e032bd4707abc6a8e901f04f1 expected=b9612bf425234ff3889852a757a32fcfcd94cb54 ;;
    5e990cef75bf6c0ff62611e754e618b75476a0b0) mapped=f7fdfd12243060e70b6e1f176148d068f6c5690f expected=6060d2ca4df8f0101c7fc432687e7f5314df3935 ;;
    78bd5e37d15bc516eec3cfc24e6bdf7d237df1cf) mapped=b63d15a0418cbc65aa39b812ae11d5b5a9f8c4d7 expected=1dcd9f98b83abca3b93a3f3e8356d5af6920a18c ;;
    560e89fc40dd9cebb930a707250a26ab912ae101) mapped=b37a75149aaf104b04f418d2bb7cdd050b95ecca expected=4d55ce71582499582c82a61a8f7a97f59b3c29df ;;
    ce3b99a21edcc668976880810f98a63df57c6fb2) mapped=f53ab56fd4e27b3079947cb4f14bee51ba2e89c6 expected=2754d684f005160e6e4de47126d6af2465cc0ff5 ;;
    bf5dc51a8f36e1c3458409b5ca7841ee5fab7ee4) mapped=155132bb52c249a682ece5968674f84b6ca550ec expected=db3ca6b896ba38a5f0134e8996ac5caf4e282945 ;;
    6d24a0295e211f2c1ca8178e851bf76f906e3590)
        base=f66e8337b1c70e481597a7f162920d154a6d04a2 published=b5df0ad6f9cfc3390c3e8f1b2321f8deca840c86
        mapped=39d915bafb6a0eda2afb08bdce5e3cd1b2904c18 expected=c9d44bf1cb0a84a1e51178ef9a52381dbf044f2a ;;
    99bf51d41b07d6499254e215e9dadbe80dd5e11e)
        base=f66e8337b1c70e481597a7f162920d154a6d04a2 published=b5df0ad6f9cfc3390c3e8f1b2321f8deca840c86
        mapped=841f15a7ecd4fe7d6390825c49815749b5403fa1 expected=d21259dc972c035c2f646eabbe80d45ac1fd34ed ;;
    8c3354c55434c09084d6807021f7eced30e8fc18)
        base=602fdfc4890ad5b59e8fb05200d11f98e3bc6e80 published=7838b563f224422eea8e387f7c59868044c55e95
        mapped=004877c16bd1f83f144015b6facb4128731dbd90 expected=009945383ffc4903eb8c3e46ffef34f01e956687 ;;
    386ace353322e19f36da07f7f4ccb1aa14d436a4)
        base=602fdfc4890ad5b59e8fb05200d11f98e3bc6e80 published=7838b563f224422eea8e387f7c59868044c55e95
        mapped=4dca47a2084200cd905d8f84455202ea5b453672 expected=2566de049436356c38ac9db979ca252a2d96fa48 ;;
    *) exec git archive --format=tar "$1" ;;
esac
tmp=$(mktemp -d)
trap 'rm -r -- "$tmp"' EXIT
export GIT_INDEX_FILE="$tmp/index"
git read-tree "$base"
git diff --binary --no-ext-diff --no-textconv --no-renames "$published" "$mapped" |
    git apply --cached --whitespace=nowarn
tree=$(git write-tree)
if [[ $tree != "$expected" ]]; then
    echo "Unexpected tree $tree for $1" >&2
    exit 1
fi
git archive --format=tar "$tree"
