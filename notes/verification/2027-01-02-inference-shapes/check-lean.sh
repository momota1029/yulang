mkdir -p "$P/oleans/Yulang"
(
    cd lean
    timeout 75 lake env lean --trust=0 -o "$P/oleans/Yulang/ConstructorCycles.olean" Yulang/ConstructorCycles.lean
    LEAN_PATH="$P/oleans" timeout 75 lake env lean --trust=0 "../$V/Join.lean"
)
