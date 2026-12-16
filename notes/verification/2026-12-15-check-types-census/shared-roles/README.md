# 同じ role 要求の共有と、タプル末尾を使う場合の測定（2026-12-16）

[§6 追補と検討案](../../../design/2026-12-15-unified-inference.md) に対応する。
実装は `59b57249d`、タプルの核と測定器は `7646dadd6`。測定は CPU 19 に固定した。

## タプル末尾の仮想入力

[測定器](../../../../tools/census/inference_time/tuple_tail.rs) は一時ビルドで
`Inputs` を実装し、通常の `evidence::resolve_in` に先頭と末尾を返す。
タプルは一つで、開始位置と要素位置を識別子に使う。要素ごとに独立した問い合わせを発生させ、
形式は一種類に固定した。候補は空、非空、要素の種別から定数時間で決まる。
二つの子の関連型の一致と答えの高さを検査する。各回新しい表で解き、表の破棄までを含む。
初回を除く 7 回の[実測](tail.csv) の中央値を示す。

| 要素数 | 先頭の要求を含む候補検索 | 時間 |
|---:|---:|---:|
| 1,000 | 2,001 | 0.536 ms |
| 10,000 | 20,001 | 6.317 ms |
| 50,000 | 100,001 | 35.427 ms |
| 100,000 | 200,001 | 73.224 ms |
| 200,000 | 400,001 | 184.919 ms |

この形では非空の各段に要素と次の末尾への辺が一本ずつあり、空で止まる。
表の項目数も要素数に比例し、各段の実時間は一定ではない。型の列や impl の索引の生成、
未確定の型の伝播、任意の行の比較、コード生成、描画は含まない。
Y3 の CLI に `('a, ..'b)` を入力した測定ではない。

```sh
t=tools/census/inference_time
python3 -B "$t/tuple_tail.py" "$out"
taskset -c 19 "$out/tail"
```

## Y3 で表現済みの二分木

[繰り返し測定](../../../../tools/census/inference_time/shared_roles.py) は公開型
`draw: () -> str` を検査する。2,048 葉の同じ木を 128 回参照した場合、
[変更前後](role.csv) で子の候補検索は 524,032 回から 4,094 回に減った。
局所束縛では辞書解決 179.940 → 1.591 ms、検査全体 273.782 → 96.552 ms。
関数の戻り値を束縛した場合は 224.935 → 1.702 ms、333.621 → 108.347 ms。
版の順序を交互に入れ替え、初回を除く 7 回の中央値を採った。計器の費用を含む。
1 回だけなら検索回数は両版で 4,094 回。全入力に対する短縮は主張しない。

`adbe0d553` と `59b57249d` の各作業ツリーで `yumark_build.py` をそれぞれ
別の出力先に実行し、変更後のツリーから比較できる。

```sh
python3 -B tools/census/inference_time/yumark_build.py "$out"
taskset -c 19 python3 -B tools/census/inference_time/shared_roles.py "$old/candidate" "$new/candidate"
```

[変更前](before.jsonl)・[変更後](after.jsonl) の二分木では、
128〜4,096 葉の HTML と Markdown の結果全体を検査した。
4,096 葉の公開型は両版とも 53,245 文字。さらに通常の CLI で 64、128、512、4,096 葉の
二分木と片側に深い木の検査、実行の出力を両版で照合した。全て一致した。
片側に深い木の 128、512、4,096 葉では公開型が `doc: …` になる制限が残る。

## 回帰と監査

[Y2 原文](raw.md) は runtime 128 件中、型検査 102、正常終了 91、標準出力一致 72、
負例の診断一致 24/28。examples 34 件中、型検査と正常終了 29、標準出力一致 25。
[入力別](raw.csv) で前回から出力が変動したのは時計を使う 3 件。
[現行例](current.csv) は 58 件とも検査と実行に成功し、公開型の省略なし。

[固定 610 件](outcomes.csv) で型検査の合否、原因、公開型に差はない。
成功 293、型検査失敗 301（Unknown 126、InconsistentTypes 57、Syntax 45、
Unsupported 39、その他 34）、実行失敗 16。[317 件の理由](../list-view/reasons.csv) は変わらない。
[直前の Rust 版との比較](paired.csv) で制約の計数は一致した。
入力ごとの中央値の合計は型検査成功 309 件で 164.112 → 163.067 ms、
拒否 301 件で 69.815 → 70.561 ms。`9881cb87f` と `adbe0d553` の crates は同じ。
[基準版との比較](timing.csv) では両版で型検査に通る 193 件で `301c0cfdf` の
56.974 ms から 49.644 ms。Y2 の保存値と比較できる 262 件は Y3 の推論 145.493 ms、
実行 85.375 ms。Y2 の build_poly 73,717.900 ms、実行 14,750.864 ms。測定区間は異なる。

Rust は fmt、check-graph、workspace check、yu-core の Clippy、
yu-core と yu-playground の全機能テスト 1,509 件が成功した。
Lean は `lake build --wfail`、`lake env lean --trust=0 -DwarningAsError=true Audit.lean`、
CI 実行例 13 本が成功した。監査対象は Yulang 103,897 宣言、SpecExamples 41 宣言。
`shared_sound` と `TupleRoles.sound` の依存は `propext`、`Classical.choice`、`Quot.sound`。
§6 の未対応項目の完了はない。宣言解決全体、一般の role 辞書、一般の payload、
Rust の伝播とスキームの対応は残る。
