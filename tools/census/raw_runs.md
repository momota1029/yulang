# Y2 原文の実行と標準出力の照合

Y2 の `a58eefc31e22141574b6f20c6a5748151c6d79f1` にある
`tests/yulang/regressions/runtime` 128 本と `examples` 34 本を個別に集計する。
[固定入力とデモの計測手順](runs.md) で作った `corpus` と `y2.jsonl` を使用する。
`--fixtures` を付けた計測結果は使わない。実行には信頼できる CLI と入力を使う。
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
`fixtures` は `temp_files` 指定数。指定のある 27 本でもプレースホルダーは
原文のままとし、一時ファイルの展開や書き込み後の内容検査は行わない。

- `typed` は `check --types` が成功し、公開型の末尾に `…` がない場合。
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
- examples は `run --host native --print-roots`。Y2 の成功時の出力を使う。
  `native_clock` は native で原文に `std::time::clock::now` がある場合。
  時刻を置換せず、比較の分母からも除かない。
- 出力列は JSON 文字列。空欄は参照なし、`""` は空文字列。
  `y2_status` と `y2_stdout` は元の計測値。Y2 の収集器はテキストモードで読み、
  2048 文字まで残す。上限に達した成功例は `possibly_truncated` とし、
  `timeout`、`missing`、`error` と同様に examples の一致数に加えない。
  runtime の Y2 計測値は常に `run --print-roots` のため、比較には契約の出力を優先する。
