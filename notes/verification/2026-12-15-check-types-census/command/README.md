# 辞書の関連型を含む引数と構造体の検索

2026-12-16。辞書の引数は `2d9b2e628`、宣言 ID からの検索は
`09691e82d`。[前回](../with/README.md) と同じ入力を使った。

## §6 の変更と照合

`role Render 'backend 'key` の method が `command 'key repr -> repr`
なら、受け手と `'key` で選んだ辞書の `repr` が引数と結果に現れる。
[統合設計](../../../design/2026-12-15-unified-inference.md) の
[Command.key_pack](../../../../lean/Yulang/DictionaryParameters.lean) と
[linked_command](../../../../lean/Yulang/MethodArguments.lean) は、
鍵の両側に任意個の関連型がある場合を扱う。後者は解決済みの宣言と到達可能な
辞書について、任意の展開深さで部分適用と引数を渡した後の結果の健全性を示す。
核の型への解釈は宣言から受け取る。数値変換とリストの中心を決める
Rust のコードまでの対応は未証明。大項目の完了は 0 件。宣言の解決、
一般の role 辞書、一般の payload、Rust の伝播とスキームの対応が残る。

Lean のビルドと公理監査を実施。Yulang 101,795 宣言と SpecExamples 41 宣言。
`linked_command` の依存は propext、Classical.choice、Quot.sound。

[比較器](../../../../tools/census/Command.lean) で 2〜5 引数の全位置を
鍵にし、残りを裸の field とリストの 2 通りにした。[28 通り](commands.csv)
で Lean が組み立てた型引数列を基に CLI の公開型を照合し、2 種の鍵による
実行結果と、実装が引数を読まない場合の誤った値の拒否も検査した。
実行結果の期待値は固定した。[Rust の回帰](../../../../crates/yu-core/tests/script_rows/command.rs)
には関数を経由する場合とリスト構築時の数値変換もある。

```sh
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/Command.lean "$PWD/../target/release/yulang"
```

## 互換性

[原文の実行](raw.md) と [162 件の照合](raw.csv) では runtime の
128 本中 102 本が型検査に成功し、91 本が正常実行、72 本が標準出力一致。
負例の診断は 24/28、ファイル内容は 20/20。examples は 34 本中 27 本が
正常実行、23 本が標準出力一致。いずれも前回と同数。

[固定 610 件](outcomes.csv) の型検査失敗 306 件、実行失敗 16 件、
正常実行 288 件は変わらない。[理由の一覧](reasons.csv) では
`yumark_static_vocab_poc`、`yumark_typed_static_vocab_poc`、
`yumark_typed_structure_poc` の各原文とコメント除去版で診断の位置が
引数の型構成子から、署名の自由な行変数 `'e` に進んだ。

前回と照合した診断分類と実行の成否は全件一致。出力の差は時計を読む
3 本とそのコメント除去版。型検査失敗の内訳は次の通り。

| 診断 | 件数 |
| --- | ---: |
| Unknown | 125 |
| InconsistentTypes | 57 |
| Unsupported | 51 |
| Syntax | 45 |
| Unhandled | 5 |
| Arity、BeforeInitialization | 各 4 |
| ModuleLoad | 3 |
| UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、MissingImpl | 各 2 |
| Ambiguous、UnsatisfiedDerive | 各 1 |

## 検索と時間

構造体の宣言 ID で名前を引き、その名前で最新の宣言を参照する。
以前は field の投影や effect の返り値から型名に戻るたびに全宣言を探索していた。
名前だけを索引に保存することで、後から登録する impl も同じ宣言で読める。
索引は宣言数に比例する領域を使う。1 回の検索は名前の長さを固定して平均 O(1)。

[計測器](../../../../tools/census/nominal_lookup.py) は各構造体に
`v:list int` を持たせ、各型につき 1 関数で `x.v` を取り出す。
起動と出力を含む release CLI の `check --types` を変更前後で交互に実行し、
全公開型を期待値と照合した。[最初の 1 組を除く 7 組](nominal.csv) の中央値。

| 宣言数 | 変更前 2d9b2e628 (ms) | 変更後 09691e82d (ms) |
| ---: | ---: | ---: |
| 128 | 11.91 | 11.51 |
| 512 | 22.85 | 21.92 |
| 2,048 | 72.96 | 68.14 |
| 4,096 | 144.91 | 132.47 |

4,096 宣言で約 8.6% 短縮した。巨大な Yumark 文書での処理時間は未測定。

[固定集合の手順](../../../../tools/census/runs.md) による [交互計測](timing.csv) は
テストとの並行実行を終えた後に再測定した。基準版 `301c0cfdf` と共通で
型を表示できた 193 件の推論中央値の合計は 59.11 → 67.91 ms、102 件で増加。
Y2 と測定値がそろう 257 件では Y3 推論 166.86 ms、実行 80.96 ms、
保存済み Y2 build_poly 67,869.30 ms、実行 14,746.04 ms。測定区間は異なる。

別に[直前の実装との比較](previous.csv) も行った。`1d875806b` と今回の
`09691e82d` で同じ 304 件が型検査に成功し、公開型も一致した。
推論中央値の合計は 3 回で 171.16 → 171.93、170.66 → 170.07、
161.57 → 161.53 ms。固定集合全体で一貫した高速化は確認できない。
