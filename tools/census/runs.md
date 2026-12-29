# 固定入力の計測とデモの実行

現行の仕様書にある例の検査は[現行仕様の例を照合する](spec_examples.md)を参照。

公開型の照合には `check --types-full` を使う。固定入力の計測でこのオプションのない旧版に限り、当時の全文表示 `check --types` を使う。
固定入力とデモの数は足さない。固定入力は `301c0cfdf` のファイルを使い、610 件で公開型の比較を続ける。
デモでは `a58eefc31` の Y2 runtime の各原本に対して、同じパスの Y3 移植、
Y2 の `cases.toml` の一時ファイルを展開したもの、原文の順で一つだけ選ぶ。
新しい playground の 11 本は別に集計する。移植元の失敗例のうち
`file_mock_text_with_rollback_on_error.yu` は Y3 で巻き戻し後の値を返すので、
`normal_y2` と `normal` が異なる。

## 再現方法

リポジトリ直下で実行する。使用するのは信頼できる回帰入力だけに限る。
各実行は一時ファイルを作る。`native` の入力は実際のホストを使う。
`unsupported` と `mock-server` は Y2 の指定を原文・整形版ともに引き継ぐ。
Y3 に未実装のプロバイダは型検査までで止める。

`ROOT` は新規の絶対パス、`Y2` は Y2 の release CLI、`LIB` は同じ版の lib。
`BASE` は基準版 CLI、`CLI` は候補版 CLI の絶対パス。どちらも
`cargo build --release --locked -p yu-core --features syntax --bin yulang` で用意する。
`FROZEN` は 301c0cfdf の作業ツリー。Y2 の入力と実行条件は同じコミットに固定する。

```sh
rev=a58eefc31e22141574b6f20c6a5748151c6d79f1
t=tools/census/inference_time
mkdir -p "$ROOT"
python3 tools/census/check_types_census.py --source-root "$FROZEN" "$ROOT/base-release" --migrated --bin "$BASE"
python3 tools/census/check_types_census.py --source-root "$FROZEN" "$ROOT/fixed-release" --migrated --bin "$CLI"
corpus="$ROOT/fixed-release/corpus"
python3 "$t/build.py" "$ROOT" HEAD
python3 "$t/compile_probe.py" "$ROOT/build" "$ROOT/rt"
python3 "$t/measure.py" "$ROOT" "$ROOT/base-release" "$ROOT/fixed-release" "$ROOT/comparison.jsonl"
python3 "$t/report.py" "$ROOT/comparison.jsonl" "$ROOT/timing.csv"
python3 "$t/runtime.py" "$corpus" "$ROOT/rt" "$ROOT/runtime.jsonl" --revision "$rev"
python3 tools/census/demo.py "$ROOT/demo" --bin "$CLI" --probe "$ROOT/rt" --revision "$rev"
python3 "$t/y2.py" "$corpus" "$ROOT/y2.jsonl" --revision "$rev" --y2 "$Y2" --full "$LIB" --cache "$ROOT/cache" --jobs 6
python3 "$t/y2.py" "$ROOT/y2-fixtures" "$ROOT/fixtures.jsonl" --revision "$rev" --y2 "$Y2" --full "$LIB" --cache "$ROOT/cache" --fixtures
cargo run --release --locked -p yu-syntax --example census_features -- "$corpus" > "$ROOT/features.tsv"
python3 "$t/join_runs.py" "$ROOT" "$ROOT/y2.jsonl" "$ROOT/fixtures.jsonl" "$ROOT/features.tsv" "$ROOT/report"
python3 -B -m unittest discover -s "$t"
```

`demo.py` は集計後、正常終了が 90 本未満または playground に失敗があれば
終了コード 1 を返す。負例のうち Y2 の標準出力と標準エラーの指定を両方満たすものは別欄に記録する。
負例の指定が `run` のときは、`check --types-full` が失敗しても `run` を起動し、
その非ゼロ終了と出力を照合する。
`test` では失敗例の診断に加えて標準出力の成功数と失敗数も照合する。型検査の成否は `typed` に残す。
たとえば引数の型が矢印と合わないとき、`check` は位置と不一致の内容を示し、
`run` は Y2 と同じく不一致の内容と位置を調べる方法を示す。
`stdout_exact` は Y2 の全文指定との照合で、空欄は全文指定なしまたは未実行。
負例の `negative_stdout` と `negative_stderr` には実行時の出力を JSON 文字列で残す。
共通の一時ディレクトリだけを除き、空の出力は `""`、未実行は空欄とする。
指定のあるファイルの最終内容に差があれば `file_mismatch` とし成功数から除く。

## `Unknown` の理由表

[理由表](../../notes/verification/fixed-unknown-reasons/reasons.csv)は、
`f65dc0195` の CLI が固定610入力の型検査で `Unknown(...)` を出した126件を、
最初に止まった箇所の理由で分類したもの。固定入力は除外・置換していない。
`file` はコーパスからの相対パス、`line` は各入力中の行（spec 原稿の行番号ではない）。

| 分類 | 件数 |
| --- | ---: |
| 一時データの置換記号を含む入力 | 54 |
| 仕様抜粋での値・束縛の省略 | 34 |
| 非公開の宣言や import を正しく拒否した負例 | 9 |
| 仕様抜粋での effect 宣言・導入の省略 | 7 |
| 除去版で import が失われた入力 | 5 |
| 単項レコードの末尾コンマがない例・負例 | 5 |
| 仕様抜粋での標準 API・エラー名の文脈の省略 | 4 |
| 仕様抜粋での role 宣言・導入の省略 | 2 |
| 参照操作の書き方で止まった仕様抜粋 | 2 |
| 非レコードのフィールド参照を拒否した負例 | 2 |
| 切り離した `with:` を解決できない仕様抜粋 | 1 |
| 未定義の値を正しく拒否した負例 | 1 |

一時データの54件は27本の原文とそれぞれの除去版。Y2のケース定義にある置換記号と
原文を照合した。原文検査でハーネスを適用すると27本とも型検査に通るが、この表では
未展開の固定入力54件すべてを数える。除去版で止まる5件も除外していない。

単独では完結しない抜粋に文脈を補っても、別の未対応が残る場合がある。
例えば `io_err` の短縮名の取り込み、直接の `&a::run`、標準 `Add` の受け手の
解決は、単なる未定義変数と同じ修正ではない。表の理由は再現できた境界までを記し、
文脈を補った入力や旧形式を書き換えた入力を固定入力の成功数に加えない。

## 計測の意味

- 固定入力の推論時間は `measure.py` と `report.py` の交互計測の中央値。
  デモの推論時間は実行プローブで最後に採取した一回の同じ区間。
  Y3 の実行時間は `inspect_at` が返すプログラムの `run_with_host` を測る。
  通常は別プロセスで 3 回の中央値を取り、失敗時は最初の失敗で止める。
- Y2 は完全版の標準ライブラリを初回実行でキャッシュし、入力ごとに一回、
  8 秒で打ち切る。前処理や lower を含む `run.build_poly`、
  `run.vm_eval` とその内側の `run.runtime_execute` を別々に残す。
  キャッシュヒットで省略された処理や計測できない時間は空欄。
  両処理系で計測区間と並列度が異なり、倍率の根拠には使えない。
- [Lean との対応](lean_features.md) は構文木による未対応箇所の一覧。
  `possible` の列は証明の成立を表さない。
