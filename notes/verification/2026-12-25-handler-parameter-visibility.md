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

## 再設置を囲むハンドラ

再設置した計算を新しいハンドラで囲む形は、上の修正の後も Script VM だけ見えていた。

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

正しい値は `2` で、修正前の `yulang run --print-roots` は `1000` だった。
入れ直した枠は要求を先に調べる。見送られた要求は、続いて `k` の呼び出しを越える。
この二つ目の越え方を `Mode::Boundary` の枠として積み、裸の再開と同じ規則を適用する。

`run(k e)` の返答 `e` は、`k` の残りとは越え方が異なる。`e` は腕自身の計算なので、
入れ直した `run` の腕からは見えず、`run(k e)` を書いた腕のハンドラからは見える。
返答には引数とは別の境界番号を割り当てる（`Passage`）。要求は返答の枠を出るときに
番号と継続を記録し、同じ継続の `Boundary` でだけ外す。返答が途中で中断され、別の
再設置の中で続きが動く場合は、そちらの `Boundary` では外れない。

呼び出し元のコールバックによる制限は、`k` の残りの行だけでなく呼び出し全体に掛ける。
入れ直した `run` の値の腕が出す要求は `k` の行に現れないため、以前は漏れていた。

枠はすべて [RequestCrossing](../../lean/Yulang/RequestCrossing.lean) の `shallow` と
`resume`・`invoke` で表せる。Lean のソースは変更していない。
静的な行には、返答の要求を「外れた後」と「外れないまま」の両方で残す。

## 残る誤り

`run` が関数の引数 `f` を受け取り、値の腕や返答で `f` を呼ぶ形は、Script VM だけ
まだ見えてしまう。次の正しい値は `10`（既定の `yulang run`）で、
`yulang run --print-roots` は `100` を表示する。この誤りは今回の修正より前からある。

```yulang
act amb:
    our pick: int -> int
act out:
    our tick: int -> int
my prog u = amb::pick 0
my run(f: () -> _, c: [amb] _) = catch c:
    amb::pick n, k -> catch run(f, k 1):
        out::tick t, q -> 100
        v -> v+2
    v -> f()
my top(c: [out] _) = catch c:
    out::tick t, q -> top(q (t+1))
    v -> v
say: top(run((\() -> out::tick 7), prog ()))
```

`f` の要求は、`f` を渡した側の境界で守られる。再設置の越え方は `c` の境界だけを見るため、
同じ `f` を渡し直した場合と、腕が新しい関数を渡した場合を区別できない。

## 照合

腕の中の局所再帰、`catch`、関数、組、別の状態を組み合わせたプログラムを乱数で作り、
それまでの返答を使って最初から実行し直す参照実装と比べた。
レジスタ機械は 1300 本すべて一致した。Script VM は 1300 本中 1297 本が一致し、
残る 3 本は再設置を囲む形だった。
可視性の投影は `lean/check-visibility.sh` に小さい再現 35 本を加えて検査した。
Lean のソースは変更していない。

再設置を囲む形は、二つの実行系を互いに比べた。`catch`、コールバック越しの再設置、
要求を出す返答、状態引数、行の種類を組み合わせた乱数を二系統用意した。
一つ目は種 5、6、7、8、9 の各 1000 本で、実行できたプログラムがすべて一致した。
修正前は種 5 だけで 114 本が異なった。二つ目は `run` に関数の引数も渡す。
種 1、2、3 の 3000 本で異なるものは 375 本から 8 本に減った。
8 本はすべて「残る誤り」の形で、修正前から値が異なる。
どちらの系統でも 2〜3 割は両方の実行系が `CallTail` として拒否した。
可視性の投影の検査には、この二系統を含む 100 本を加えた。
