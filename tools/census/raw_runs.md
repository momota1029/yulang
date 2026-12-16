# Y2 原文の実行と標準出力の照合

Y2 の `a58eefc31e22141574b6f20c6a5748151c6d79f1` にある
`tests/yulang/regressions/runtime` 128 本と `examples` 34 本を個別に集計する。
[固定入力とデモの計測手順](runs.md) で作った `corpus` と `y2.jsonl` を使用する。
参照用の計測には `--fixtures` を付けず、原文を保存しておく。
実行には信頼できる CLI と入力を使う。
原文の `examples/config-file-text/file_edit.yu` は Linux で
`/tmp/yulang-cookbook-todo.txt` に書き込むため、他の処理と作業先を共有しない環境で実行する。

```sh
python3 -B -m unittest discover -s tools/census
python3 -B tools/census/raw_runs.py "$ROOT/raw" --bin "$CLI" \
  --corpus "$ROOT/fixed-release/corpus" --y2-jsonl "$ROOT/y2.jsonl"
```

`raw.csv` は 1 ファイル 1 行。`summary.md` に集計、Y2 の版、CLI と参照結果の
SHA-256 を記録する。各ソースは Git の blob から直接読み、一時ディレクトリに
モジュールの階層と入力データを復元する。参照用の `main__*` のソースおよび
実行前後のファイルを blob とバイト単位で照合し、不一致なら集計を止める。
移植版、整形版、コメントや `use` を除いた版は用いない。

## 一時ファイルを使う 27 本

Y2 の同じ版の `crates/yulang/src/contract.rs` にある
`materialize_contract_run_case` と `assert_contract_temp_files` に従う。
`fixtures` は `cases.toml` の `temp_files` の指定数。
指定があるときだけ、原文ツリーとは別の一時ディレクトリをケースごとに用意し、
指定順に `temp-0.txt` などのファイルに初期内容を書き込む。
`missing` は作成せず、`directory` は `temp-0.dir` などのディレクトリを作る。
実行用の `main.yu` では指定されたプレースホルダーをすべて置き換える。
`as_str` は絶対パスの文字列リテラル、それ以外は
`(std::text::path::of_bytes (std::text::str::to_bytes "…"))` を使う。
Y2 の Rust の文字列表示と [demo.py](demo.py) の引用符とバックスラッシュの
エスケープを一致させるため、一時ディレクトリには印字可能な ASCII のパスを使う。

`input_sha256` は置換前の Git blob の内容、`executed_sha256` は
`check --types-full`（旧版は `check --types`）と実行コマンドに渡す同一ファイルの内容に対するハッシュである。
`expanded` が真のときは一時ディレクトリの名前が入るので後者は実行ごとに変わる。
この 27 本は実行後に `expect_contents` があるファイルだけを改行も含めて照合する。
`file_checks` に検査数、`file_mismatches` に不一致や読み出し失敗のプレースホルダーを記録する。
以前の集計と比較するときは別の出力先に `--raw-placeholders` を付けて実行する。
この場合は 27 本も展開せず、ファイル検査も行わない。

## 判定

- `typed` は `check --types-full`（旧版は `check --types`）が成功し、公開型の末尾に `…` がない場合。
  検査の成否にかかわらず、別プロセスで実行する。
  `check_ns` と `wall_ns` はそれぞれ CLI 起動を含む経過時間で、推論単体の時間ではない。
- `exit_zero` は実行コマンドの正常終了。`normal` はそのうち負例を除いたもの。
  `matched` はさらに期待する標準出力と全文一致したもの。
  `stdout_exact` 単体では、失敗時の空出力同士も一致し得る。
- runtime は Y2 の `cases.toml` の `run` 127 本と `test` 1 本。
  `host` と `print_roots` に従い、`expect_stdout` と比較する。
  Y3 の CLI は Y2 の `std` と `backend` の選択を受け付けないので、指定は記録のみ。
  負例 28 本の `diagnostic_match` は失敗終了と両出力の指定を検査する。
  `test_runner_captured_output.yu` は `test` の失敗が期待値であり、
  全件を `run --print-roots` にした計測とは集計が異なる。
- `contract_match` は runtime の終了結果、標準出力、指定された標準エラー出力、
  ファイル内容がすべて合った場合。正例と負例の両方を含む。
  `normal` と `matched` は従来どおりファイル内容とは独立に記録する。
  Y2 の実行キャッシュ有無の比較は含まない。examples と
  `--raw-placeholders` で未展開の 27 本は空欄とし、この判定の分母に含めない。
- examples は `run --host native --print-roots`。Y2 の成功時の出力を使う。
  `native_clock` は native で原文に `std::time::clock::now` がある場合。
  時刻を置換せず、比較の分母からも除かない。
- 出力列は JSON 文字列。空欄は参照なし、`""` は空文字列。
  `y2_status` と `y2_stdout` は元の計測値。Y2 の収集器はテキストモードで読み、
  2048 文字まで残す。上限に達した成功例は `possibly_truncated` とし、
  `timeout`、`missing`、`error` と同様に examples の一致数に加えない。
  runtime の Y2 計測値は常に `run --print-roots` のため、比較には契約の出力を優先する。

## 保存した関数の行と Lean の具体化判定

リポジトリのルートから以下を実行する。`$CLI` は検査する Y3 の実行ファイル、
`$ROOT` は計測用ディレクトリである。

```sh
(cd lean && lake build Yulang.FieldInference)
python3 -B tools/census/field_rows.py "$ROOT/fields" --bin "$CLI"
```

[field_rows.py](field_rows.py) は、関数を持つ field が 1・2・4 個、外側の
構造体が 0・1・2 段のソースを、名前付き構造体と位置付き構造体について作る。
名前付き構造体では初期化の配置を、位置付き構造体では field の宣言と、それに対応する
初期値の順序を反転する組合せも試す。外側の位置付き構造体は単一の field を `.0` で辿る。
各方式 39 件。片方だけを照合するときは `--form named` または
`--form positional` を指定する。

一つの親につき操作一つとし、関数はそれぞれ異なる親の要求を送る。
CLI の公開型から関数名、引数と結果が `()` であること、行が単一の親であることを
読み取る。実行用に各操作を別の整数で識別する `*.probe.yu` も作り、
`catch` で最初の要求を再開せずに記録する。要求を出さずに終了した場合の値は
操作を識別するどの値とも異なる。配置から決まるキー、公開型のキー、実行で得たキーが
すべて一致しなければ失敗する。生成した入力と `agreement.csv` を出力先に残す。

[FieldRows.lean](FieldRows.lean) は同じ宣言順の構造を Lean の核で独立に構成する。
位置付き構造体では `FieldInference.resolvePosition` を呼ぶ。受け手の宣言順と
選んだ位置が一致すること、範囲外の添字や、非公開・名前付きレイアウトへの位置選択を
拒否することを各層で検査してから、得られた field を核の項にする。
`FieldInference.infer` のスキームに対し、`checkInstance` が実測した単一キーを
受理し、空行と別の単一キーを拒否した場合だけ `agree` とする。位置付き構造体では
別の field のキーをすべて試す。未決定や件数違いも失敗になる。

この検査は Rust の構文から核へ翻訳するものではない。対象は、直接構築した構造体に
格納した unit 関数の呼び出しで、構造体の宣言も同じソースにある。一般のスキームの同値性、
別ファイルでの可視性、複数要求、保護付きの捕捉や再開の対応は一括で検査していない。

## 関数 field を取り出した別名の量化

[RankedFields.lean](RankedFields.lean) は、二引数から一つを返す関数と、
nullary callback を一度呼ぶ関数について、Lean の宣言済み field の
スキームから受理・拒否を計算し、CLI の結果と比較する。名前付きと位置付きで
同じ field の署名と本体を使い、直接の射影と射影の別名を区別して検査する。

```sh
(cd lean && lake build Yulang.RankedFields)
(cd lean && lake env lean --trust=0 --run ../tools/census/RankedFields.lean "$CLI")
(cd lean && lake env lean --trust=0 --run ../tools/census/RankedFields.lean "$CLI" --positional)
```

各方式で 36 件。うち 32 件は、二引数から一つを返す field に整数と文字列を渡す。
受理時は結果の値まで照合し、拒否時は型の不一致を確認する。残る 4 件は、
callback を含む関数宣言を型検査する。受理時の実行は定数 `42` を確認するもので、
callback を実際に呼び出す検査ではない。
構造体の型引数と field の量化が混在する一般のスキームや、名前解決の対応を
この照合だけで判定するものではない。
