mkdir -p "$P/oleans/Yulang"
(
    cd lean
    timeout 75 lake env lean --trust=0 -o "$P/oleans/Yulang/ShapeEnvelope.olean" Yulang/ShapeEnvelope.lean
    LEAN_PATH="$P/oleans" timeout 75 lake env lean --trust=0 "../$E/Seed.lean"
)
