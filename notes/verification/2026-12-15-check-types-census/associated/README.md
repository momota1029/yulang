# 辞書の関連出力に現れる構造体

2026-12-16。出力と上界の推論は `d40925d17`、転送は `2bd3d90a3`。
[設計文書](../../../design/2026-12-15-unified-inference.md)に §6 の範囲を記した。

## §6 と実装

[Outputs.sound](../../../../lean/Yulang/AssociatedOutputs.lean) は §6 の任意の
到達可能な要求に対し、一つの実装の選択で、各関連名について計算された値と
宣言的導出が一致することを両方向に示す。実装が既定値を使う場合も含む。
[Traversal.sound](../../../../lean/Yulang/DictionaryTraversal.lean) は同じ出力を
返す前提への転送と二項演算が混在する木に拡張した。転送は一ステップで
スタックを変えない。評価木とソースの対応、個々の葉と演算の意味は入力。

今回完了に移した大項目は 0 件。宣言の解決、一般の role 辞書、一般の payload、
Rust の伝播・スキームとの対応が残る。Lean の各関連名の読み出しと、
複数の出力を同時に使用する method 全体の実装・証明は区別する。
Rust で今回追加した出力定数は型引数のない構造体。項目が同じ別の宣言や
スカラーとは一致しない。出力に任意の型式を使えるところまでは扱っていない。

[照合器](../../../../tools/census/QualifiedExecution.lean)に引数なしの構造体
`tag {field:int}` を返す場合を加えた。受け手だけの method と、追加のキーを持つ
method について、転送 0、1、2、3、4、8、16 段、純粋な葉と `ask` の葉（応答 17、42）を
比較する。各段で選ばれた実装と関連出力を Lean で計算し、公開型全文と
最終結果を CLI と照合する。実行時には単一 field を取り出した整数を比較する。

```sh
cargo build --release --locked -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/QualifiedExecution.lean \
  "$PWD/../target/release/yulang" --nominal
```

## Y2 Yumark の残り

原文の最初の診断を列挙する。関連出力の実装だけで通る例はまだない。
`yumark_effectful_injection_capstone.yu` は引き続き実行できる。

|原文（yumark_ 以下、拡張子 .yu）|行|最初に止まる場所|
|---|---:|---|
|lowering_plain_text_poc|3|`'[hello world]` の先頭の引用符|
|static_vocab_poc|89|キーと関連型の両方が入る `render_doc 'format repr`|
|typed_static_vocab_poc|14|`render_yumark 'format repr`。第 2 引数は field に現れない|
|typed_structure_poc|15|同じく `render_yumark 'format repr`|
|value_model_poc|13|単項 role に属する高階の `(() -> [Yumark] str) -> str`|
|value_model_poc2|31|署名に出る自由な行変数 `'e`|

キーと関連型の両方を受け取る上の 3 件にも `['e]` がある。自由な行変数に
ついての決定は保留中。原文を書き換えて成功とする例は含めていない。

## 転送の測定

[測定用ソース](../../../../tools/census/inference_time/nominal.rs)は、最後の
`token` まで `wrap` をたどり、同じ型 `tag` を返す例を生成する。各段の辞書の
前提を調べ直す処理を除いた。子の出力が親と同じ構造体に制約された転送に限る。
`--local` では関数内で組み立て、公開型が `root: () -> tag` であることも検査する。
両形式で実行結果は `"yes"`、トレースは空。

|束縛|段数|子の辞書検索回数（前 → 後）|検査とコンパイル ms（前 → 後）|実行 µs（前 → 後）|
|---|---:|---:|---:|---:|
|関数内|16|152 → 32|0.943 → 0.798|4.223 → 1.561|
|関数内|32|560 → 64|1.550 → 1.017|5.726 → 1.315|
|関数内|64|拒否 → 128|拒否 → 1.671|未実行 → 1.724|
|関数内|128|拒否 → 256|拒否 → 2.686|未実行 → 1.903|
|関数内|256|拒否 → 512|拒否 → 5.346|未実行 → 3.463|
|トップレベル|16|168 → 48|1.083 → 0.989|5.393 → 1.601|
|トップレベル|32|592 → 96|2.336 → 1.763|9.828 → 2.254|
|トップレベル|64|拒否 → 64|拒否 → 4.421|未実行 → 4.914|
|トップレベル|128|拒否 → 128|拒否 → 5.664|未実行 → 4.796|
|トップレベル|256|拒否 → 256|拒否 → 7.162|未実行 → 4.159|

前は `d40925d17`、後は `2bd3d90a3`。拒否は `Unsupported(OperatorChain)`。
トップレベルでは 64 段から辞書解決の開始回数も 4 回から 2 回に変わる。
関数内では変更後の開始回数は全サイズで 3 回、子の検索回数は段数の 2 倍。
これは同じ構造体を転送する鎖での観測であり、一般の文書の推論時間の評価は残る。

Linux x86-64、Core i7-12700、論理 CPU 19、Rust 1.100.1、release、計測コード込み。
各サイズで初回を除く 3 回の中央値。拒否は初回で終了。`inspect_script` は
検査から実行用プログラムの生成までを含む。関数内 32 段の測定範囲は
1.478–1.578 → 1.014–1.029 ms。トップレベルは別のビルドと並行した。
全測定値は関数内の[前](local-old.jsonl)・[後](local-new.jsonl)と
トップレベルの[前](chain-old.jsonl)・[後](chain-new.jsonl)に記録した。
`stats.constraints` の添字 6、7、8 がそれぞれ解決開始、前提の評価、子の検索。

各版の作業ツリーで、空の出力先を `out` に指定して
`python3 -B tools/census/inference_time/yumark_build.py "$out"` を実行する。
同じ絶対パスを使って、この記録を含む版から以下を実行する。

```sh
PYTHONPATH=tools/census/inference_time python3 -B - "$out" <<'PY'
import sys
from pathlib import Path
from compile_probe import compile_probe
p = Path(sys.argv[1])
compile_probe(p / 'build', 'nominal.rs', p / 'chain', ['yu_core', 'serde_json'])
PY
taskset -c 19 "$out/chain" > "$out/chain.jsonl"
taskset -c 19 "$out/chain" --local > "$out/local.jsonl"
```

## 回帰と全体の時間

Lean と CLI の照合は[構造体出力 42 件](nominal.csv)、
[既存の転送 66 件](../traversal/agreement.csv)、
[受け手 20 件](../receivers/receivers.csv)が一致。後二者の CSV は前回と同一。
Lean のビルドと公理監査を通過し、`Outputs.sound` と `Traversal.sound` で
参照した公理は `propext`、`Classical.choice`、`Quot.sound`。
`exact_selection` は `propext`、`Quot.sound`。Rust は workspace の check、fmt、
依存グラフ、yu-core の Clippy と yu-core・yu-playground の全機能テスト
（1,416 件）を通過した。

[Y2 原文](raw.csv)の[実行条件](raw.md)には Y2 の fixture 置換 27 件を含む。
runtime 128 件中、型検査 102、正常実行 91、標準出力一致 72、負例の診断一致 24/28。
examples 34 件中、型検査・正常実行 27、標準出力一致 23。
[前回](../receivers/README.md)と公開型、成否、出力の一致判定は全件同じ。
時計を読む 3 例で時刻が、ファイルの負例 2 件で一時パスが変わった。
現行の全サンプルと Wasm の実行は再計測していない。

[固定 610 件](outcomes.csv)の型検査成功 302、正常実行 286。失敗 308 件は
Unknown 127、InconsistentTypes 57、Unsupported 51、Syntax 45、Unhandled 5、
Arity と BeforeInitialization が各 4、ModuleLoad 3、UnknownDeriveField、
AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、MissingImpl が各 2、
Ambiguous と UnsatisfiedDerive が各 1。診断と成否は全件で前回と一致した。

[交互計測](timing.csv)は[固定集合の手順](../../../../tools/census/runs.md)に従った。
基準版 `301c0cfdf` と共通で型を表示できた 193 件の推論中央値の合計は
50.64 → 54.86 ms。86 件で増加した。両言語の計測値がある 256 件では Y3 の推論
140.29 ms、実行 106.92 ms。保存済みの Y2 は build_poly 67,720.80 ms、
実行 14,745.38 ms。両言語で測定区間が異なり、別の処理も並行したため参考値とする。
