# 式の with と強連結成分の分割

2026-12-16。式の局所宣言は `dc7e41749`、逆辺の連続配置は `1d875806b`。
[前回](../arguments/README.md) と入力ごとに照合した。

## 名前解決と §6

[§3.5](../../../../spec/03-expressions.md) の二つの `area` は、いずれも
関数を呼ぶ前に型検査を通る。別途 `area 2` を呼ぶと約 12.56636 と 12 を得る。
[回帰テスト](../../../../crates/yu-core/tests/script_rows/with_scope.rs) では
private な補助関数を介した初期化前の読み出し、未使用の式の評価順、
行と値の型、入れ子と局所多相も検査する。

[WithScope.sound](../../../../lean/Yulang/WithScope.lean) は非再帰の宣言列で
初期化順の候補と名前の解決を検査し、解決後の項に対する §6 の健全性を与える。
`resolve_stored` は順序を変えられる右辺が解決後も値になることを示す。
公理監査は Yulang 101,757 宣言と SpecExamples 41 宣言で通過。
`sound` の公理は propext、Classical.choice、Quot.sound。
[適用範囲](../../../design/2026-12-15-unified-inference.md) の通り、Rust の
順序の生成と全構文に対する対応は未証明。今回完了した大項目は 0 件。
宣言の解決、一般の role 辞書、一般の payload、Rust の伝播とスキームの対応が残る。

```yulang
our f (x:int) = (x,y) with:
    my x = 7
    our y = g 0
    my g = \z -> x
f 42
```

[比較器](../../../../tools/census/WithScope.lean) は宣言順 6 通りと
`x` の修飾子 3 種の積をとる。Lean で局所名を解決して FieldInference の
コードを実行し、CLI の実行結果と比較する。公開型は別に固定した
`int -> (int, int)` と照合する。[18 件](scope.csv)すべてで一致した。
`my` のときだけ先頭が 42、クロージャが読む値は常に 7。

```sh
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/WithScope.lean "$PWD/../target/release/yulang"
```

## 互換性

[原文の実行記録](raw.md) と [162 件の照合](raw.csv) では、Y2 の fixture 置換を
含む runtime 128 本で型検査 102、正常実行 91、標準出力一致 72、負例の診断一致
24/28。examples 34 本で正常実行 27、標準出力一致 23。前回との差は時計を使う
3 本の時刻。実行数と一致数は変わらない。

[固定 610 件](outcomes.csv) は型検査失敗 308 → 306、実行成功 288、実行失敗 16。
変化は `spec/03-expressions__L194.yu` の pi と `L204.yu` の c が解決した 2 件。
残る 608 件の公開型、診断、成否は同じ。実行の返り値の差は上記の時計 3 本と
加工版だけ。[理由一覧](reasons.csv) は前回の 324 行と照合し、解決した 2 行を除いた。
負例や置換前の断片が含まれる。

| 診断 | 件数 |
|---|---:|
| Unknown | 125 |
| InconsistentTypes | 57 |
| Unsupported | 51 |
| Syntax | 45 |
| Unhandled | 5 |
| Arity、BeforeInitialization | 各 4 |
| ModuleLoad | 3 |
| UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、MissingImpl | 各 2 |
| Ambiguous、UnsatisfiedDerive | 各 1 |

## 時間

[固定集合の手順](../../../../tools/census/runs.md)による[交互計測](timing.csv)。
基準版 `301c0cfdf` と共通で型を表示できた 193 件の推論中央値の合計は
51.44 → 56.71 ms、102 件で増加。両言語で測定値のある 257 件は Y3 の推論
143.98 ms、実行 81.13 ms、保存済み Y2 の build_poly 67,869.30 ms、
実行 14,746.04 ms。測定区間が異なる。ビルドも並行し、前回とは対象件数が違う。

[分割単体の比較](scc_pair.rs) は 4 頂点の有向グラフ全 65,536 通りで、
保留なしと頂点 0、3 の保留の両方について、成分番号、成分内の順序、
一般化の可否が旧版と一致することを検査した。逆辺の格納を頂点別の配列から
開始位置と辺の 2 配列に変更し、保留なしのときは可否の再走査も省いた。
計算量は O(V+E) のまま。隣接する 2 頂点間の相互再帰と 2、128 頂点前への
依存がある 65,536 頂点の入力で、[初回を除く 3 組](scc.csv) の中央値は
4.16 ms（4.11–4.71）から 3.53 ms（2.62–3.78）へ約 15% 短縮した。
推論全体で同じ短縮は確認できていない。

```sh
dir=$(mktemp -d)
git show dc7e41749:crates/yu-core/src/recursive/graph.rs > "$dir/yu-local-before.rs"
git show 1d875806b:crates/yu-core/src/recursive/graph.rs > "$dir/yu-local-after.rs"
cp notes/verification/2026-12-15-check-types-census/with/scc_pair.rs "$dir/"
rustc --edition=2024 -O "$dir/scc_pair.rs" -o "$dir/pair"
"$dir/pair"
```
