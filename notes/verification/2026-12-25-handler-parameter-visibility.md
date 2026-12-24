# ハンドラの引数注釈と、再開後の可視性

Date: 2026-12-25

[効果の規則](../../spec/05-effects.md) §5.4 では、`run(c: [amb] _) = catch c: ...` の
腕が新しく置くハンドラから、`c` の `amb` 以外の要求は見えない。
既定のレジスタ機械はこのとおりに動く。`--print-roots`、PDF 出力、
Playground が使う Script VM では、腕の中で継続を再開したときに見えていた。

## 修正した範囲

関数の本体がすぐ `catch c` になる形では、引数の境界が枠にも要求にも記録されて
いなかった。`Visibility::cross_action` で記録し、同じ境界を再設置の返答にも使う。
[回帰テスト](../../crates/yu-core/tests/script_resumed_hygiene.rs) は、直接の再開、
`|` で渡す形、他の引数がある形、見えてよい行（`[amb, out]` と `[_]`）、
継続を関数の外へ持ち出した形を、注釈から求めた値と比べる。

## 残る誤り

再設置した計算を新しいハンドラで囲む形は、Script VM だけまだ見えてしまう。

```yulang
act amb:
    our pick: int -> int
act out:
    our tick: int -> int
my top(c: [out] _) = catch c:
    out::tick t, q -> top(q (t+1))
    v -> v
my prog u =
    my a = amb::pick 2
    out::tick a
my run(c: [amb] _) = catch c:
    amb::pick n, k -> catch run(k 1):
        out::tick t, q -> 1000
        v -> v
    v -> v
say: top(run(prog ()))
```

`yulang run` は `2`、`yulang run --print-roots` は `1000` を表示する。正しい値は `2`。
この誤りは今回の修正より前からある。再設置の `Control::Resume` は挟まった
ハンドラの一覧（`between`）を渡さず、振り分け側も再開の直後の枠が有効なときは
一覧を読まない。直すには、`effects/graph.rs` の静的な到達と、
[DispatchKernel](../../lean/Yulang/DispatchKernel.lean) が扱う振り分けの両方を変える必要がある。

## 照合

腕の中の局所再帰、`catch`、関数、組、別の状態を組み合わせたプログラムを乱数で作り、
それまでの返答を使って最初から実行し直す参照実装と比べた。
レジスタ機械は 1300 本すべて一致した。Script VM は 1300 本中 1297 本が一致し、
残る 3 本は上の形だった。
可視性の投影は `lean/check-visibility.sh` に小さい再現 35 本を加えて検査した。
Lean のソースは変更していない。
