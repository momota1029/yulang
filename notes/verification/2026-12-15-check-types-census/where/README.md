# 関数の where と辞書を繰り返し使う場合の推論時間

2026-12-16。実装は `21394e536` と `234efc40f`。
[統合設計 §6 追補](../../../design/2026-12-15-unified-inference.md)、
[前回の集計](../method-blocks/README.md)を参照。

## 対応範囲

`where 'doc: Read int` を関数の引数に結び付ける。本文でも同じ辞書を
要求したら、両方の上界を使う。本文が定数を返すときにも呼び出し側には
辞書が要る。閉じた局所関数の宣言と別名だけでは辞書を新たに要求しない。
[回帰テスト](../../../../crates/yu-core/tests/script_rows/where_clauses.rs)
には可変のキー、固定した struct のキー、左右の子の辞書を使う impl、
関連型の数値の上界、未使用の要求、辞書不足、未束縛の変数がある。
途中の版では標準の `Add` を登録先の違う利用者定義の role から探し、
`spec/06-roles__L103.yu` が失敗した。標準演算の推論への接続を追加して再計測した。
既存の期待値の変更はない。

[BindingClauses.sound](../../../../lean/Yulang/BindingClauses.lean)
は引数の束縛表と本文の辞書要求を入力に、明記分との和の正確さと
インスタンスごとの辞書解決、宣言のリンク、任意の深さの安全性を示す。
明記した要求の解決は本文での使用を前提にしない。
§6 の未完の大項目は宣言解決、一般の role 辞書、一般の payload、
Rust の伝播とスキームの対応の 4 件。今回完了した大項目は 0 件。

[比較器](../../../../tools/census/Members.lean) の `--where` で、Rust では
最初の method 呼び出しを単項の制約を持つ補助関数に置き、Lean では同じ
呼び出しを含む client に明記分を追加した。辞書が一つにまとまること、
公開型と行、実行結果を、宣言順と実装順各 6 通り、最初の method 2 通り、
関連行 2 通りで照合した。[正常例 144 件と拒否例 18 件](members.csv) が一致した。
拒否例は method の欠落・重複・未宣言の名前である。公開型の文字列の組み立て、
Rust での補助関数の抽出、数値の変換、変数間の共有を一般に証明したものではない。

## 互換性

[現行の例](current.csv) は examples 47 本と web/playground/examples 11 本。
release CLI の `check --types` と `run --print-roots --host native` に全件成功し、
公開型の省略はなかった。ブラウザと Wasm は今回未検証。

[Y2 原文](raw.md) と [個別結果](raw.csv) は runtime 128 本のうち型検査 102 本、
正常実行 91 本、標準出力一致 72 本、意図した診断 24/28 本。
examples は 34 本のうち型検査と正常実行 27 本、標準出力一致 23 本。
前回と同数。標準出力の差は[前回の内訳](../method-blocks/README.md)を参照。
旧 Yumark の role の自由な行変数を外した調査用入力も、左右の HTML を
合成する impl の本体で止まる。この入力は成果に数えていない。

[固定 610 件](outcomes.csv) の型検査失敗は 306 件、実行失敗は 16 件、
正常実行は 288 件。[個別の理由](../command/reasons.csv)は前回と同じ。
型検査失敗は Unknown 125、InconsistentTypes 57、Unsupported 51、Syntax 45、
Unhandled 5、Arity と BeforeInitialization 各 4、ModuleLoad 3、
UnknownDeriveField・AmbiguousImpl・NonExhaustiveCase・UnresolvedMethod・
MissingImpl 各 2、Ambiguous と UnsatisfiedDerive 各 1。

## 速度

[繰り返しの計測器](../../../../tools/census/inference_time/role_inputs.py)
は同じ関数の中で `d.read k` を繰り返し、前の結果を次の引数には使わない。
公開型 `'a -> 'b -> 'c where 'a: Read('b, item = 'c)` が変わらないことを毎回確認する。
入力ごとに `9b9dc6189` と `234efc40f` の順を交替し、最初の 1 回を除いた
9 回の推論時間の中央値を記録した。構文解析、表示、実行時間を含めない。

| 呼び出し数 | 前回の実装 (ms) | 今回の実装 (ms) |
|---:|---:|---:|
| 4 | 0.206 | 0.182 |
| 32 | 0.598 | 0.315 |
| 128 | 5.290 | 0.710 |
| 256 | 20.160 | 1.149 |
| 512 | 95.340 | 2.077 |
| 1024 | 461.526 | 4.073 |

[元の数値](repeated.csv) は ns 単位。この例では変数の組が決まっており、
全ての呼び出しの対を調べずにまとめられた。関連型を次の入力に渡す例や
Yumark 文書全体の計算量はこの測定からは分からない。

[固定集合の手順](../../../../tools/census/runs.md) による [交互計測](timing.csv)
では、基準版 `301c0cfdf` と今回の両方で型を完全に表示した 193 件について
推論時間の中央値の合計は 53.43 → 60.17 ms、101 件で増加した。
両言語で時間が得られた 257 件の合計は Y3 の推論 148.76 ms、実行 82.13 ms。
保存した Y2 の build_poly は 67,869.30 ms、実行は 14,746.04 ms。
Y2 と Y3 は測定区間が異なる。

## 検査

fmt、依存グラフ、workspace check、yu-core 全 feature の clippy、
yu-core と yu-playground の全 feature の 1,439 テスト、Lean CI の実行例 13 本が成功。
公理の許可リストは Yulang の 102,232 宣言と SpecExamples の 41 宣言で通過した。
`exact_requirement`、`union_exact`、`index` は propext と Quot.sound、
`sound` はさらに Classical.choice に依存する。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
python3 -B tools/census/inference_time/role_inputs.py "$before/candidate" "$after/candidate"
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/Members.lean "$PWD/../target/release/yulang" --where
```

`before`、`after` には上記の各コミットで作成した計測器のディレクトリを指定する。
