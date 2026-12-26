# ファイルの単語照合と短い capture

2026-12-26 JST。[行照合の例](../../examples/config-file-text/slowest.yu)と
[ブラウザの集計例](../../apps/yumark-app/examples/latency.yu)で使う
`~"GET /api/:resource took :duration ms{ending = ..}"` を対象にした。
言語仕様、標準ライブラリ、集計方法は変更していない。

## どの処理を省いたか

- [認識器](../../crates/yu-core/src/recursive/branch/recognizer.rs)は ASCII の英数字と
  アンダースコアをバイトで読み、最初の非 ASCII 文字の先頭から元の Unicode 述語に戻る。
  単語を読む量は長さに比例する。書記素の列挙は局所的に境界を確定できないときに
  初めて始める。列挙の起点は引き続き元の入力である。
- 途中の `..` に空でない必須のリテラルが続くときは、その文字列の開始候補を
  順に探す。重なる区切りを拾い、書記素を分割するものを除く。失敗位置を返す
  接頭辞照合には適用しない。`Fresh.Rule.skip_silent_misses` の前提は、除外した位置で
  後続の処理が観測を残さず失敗することである。
  複数の `..` がある場合、後の `..` では調べ終えた範囲の始点だけを覚える。
  同じ規則の同じ選択肢の中で先の区切りを変えても、後の `..` が試せるのは
  その位置から先のすべての書記素境界であり、既に失敗した部分を再び探す必要はない。
  開始候補を制限しても、そこから始まるリテラルの末尾は以前の境界を越えてよい。
  `Fresh.Rule.skip_exhausted_span` は同じ後続処理で、既に試した範囲が観測を残さず
  失敗したことを前提に、取り出す文字列の始点が変わる場合を扱う。
- 通常の CLI のレジスタ機械は全体照合に成功した後、8 バイト以下の文字列を
  レジスタに直接収める。入力行への参照は残さない。比較、表示、十進整数の読取りは
  文字列を借用できる。一般のスカラー表現を要求されたときに変換する。
  [Web の例](../../apps/yumark-app/examples/latency.yu)は共通の単語走査を使い、
  このレジスタ表現は使わない。
- 値から読み出した関数が閉じた `V::Function` の場合も、直接指定と同じ条件で
  呼出しを短縮できる。ファイルの `fold_lines` に渡した関数は境界を越えるため
  通常の呼出し手順が必要であり、ここで短縮した呼出しには含めない。

[Fresh.Rule](../../lean/Fresh/Rule.lean) の `wordFast_exact` と `captures_exact` は、
局所判定が答えを返すときに元の述語と一致すること、格納できた文字列は読み戻せることを
それぞれ仮定する。後者では格納できない値も含め名前、順序、内容が保存される。
UTF-8 実装と Rust の呼出し規則全体の証明は含まない。

## ファイルの処理

[前回の入力](2026-12-24-file-patterns.md)と同じ 400,000 行、13,000,000 バイトを使用した。
[access.txt](../../examples/config-file-text/access.txt)の 6 行に次の 2 行を足し、
この 8 行を 50,000 回並べた。追加した 1 行目の末尾は CRLF、他は LF である。

```text
GET /api/service_inventory_snapshot_2026 took 132 ms
GET /api/billing_account_summary took 12 ms
```

8 行中、形の合う 6 行で 18 個の文字列を取り出す。うち 16 個が 8 バイト以内であり、
この入力で計 800,000 個になる。従来これらの格納に使った `Arc<str>` と `Rc<Value>`
の生成を省ける。これは入力から数えた値であり、プロセス内の全割当て数の実測ではない。
所要時間には起動、コンパイル、読込み、集計、出力を含める。

```sh
YULANG_CACHE=off "$binary" run examples/config-file-text/slowest.yu -- "$log"
```

比較元は `853f7dfa5f`、比較先は同じ版に単語の走査、書記素境界の遅延初期化、
短い文字列の格納、閉じた関数の呼出しの変更を載せた中間版である。
ともに Rust 1.100.1、`cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang`
相当。WSL2 Linux x86_64、Core i7-12700 の論理 CPU 6 に `taskset -c 6` で固定した。
比較元の作業ディレクトリで上記のコマンドを Rust の `Command::output` から実行し、
`Instant` の差と `getrusage(RUSAGE_CHILDREN)` の user + system の差を記録した。
旧→新で各 1 回予熱し、新→旧、旧→新、新→旧の 3 組を測定した。
予熱を含む起動は計 8 回、全体で約 7 秒。全回で終了成功、標準エラーは空で、
ファイル名に続く `requests=250000 total=13200000ms peak=132ms /api/service_inventory_snapshot_2026`
までの出力が期待値と一致した。

| 400,000 行あたりの秒数 | 比較元の中央値（範囲） | 中間版の中央値（範囲） |
| --- | --- | --- |
| 実時間 | 0.868156（0.838949–0.984353） | 0.819778（0.779180–0.868254） |
| CPU | 0.862699（0.838040–0.943017） | 0.818388（0.778565–0.839195） |

実時間の中央値は 5.57 % 小さいが、観測範囲が重なる。安定した高速化を判断できる差は
検出しなかった。この比較には `4db0a6abcc` までに入ったパーサーの変更、その上で加えた
途中の `..` の探索、短い文字列を含むリストの部分参照の扱いは入っていない。
最終版の時間、入力サイズを変えたときの傾向、Wasm の速度は未計測である。

## 回帰検査

`4db0a6abcc` に今回の変更を合わせ、次を実行した。フィルターはテスト名の部分一致である。

```sh
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_BUILD_JOBS=1
cargo test --locked -p yu-core --features syntax,pdf --test cps_runtime --lib -- \
  'recognizer::tests::' 'captures_fit_in_a_register' 'patterns::' 'standard::' 'regular::' \
  'callbacks::' 'direct::' --test-threads=1
cargo test --locked -p yu-core --features syntax,pdf \
  --test script_rule --test script_text --test script_file_chunks -- --skip bioc_files:: --test-threads=1
cargo test --locked -p yu-core --features syntax,pdf --test cli_cps 'host::' -- --test-threads=1
```

- ライブラリ 8 件、`cps_runtime` 121 件が成功した。ASCII 全 128 通りと非 ASCII の
  境目、空文字列、8 バイトと 9 バイト、結合文字、絵文字、重なる区切り、呼出し先を
  値で選んだときの出力と呼出し経路を含む。
- [認識器の単体検査](../../crates/yu-core/src/recursive/branch/recognizer/tests.rs)では
  長さ 0 から 8 までの `a` と `b` の全 511 文字列、区切りの組 5 種について、
  各境界を試す経路と全体照合の成否と二つの取り出し結果を比較した。別の試験では
  `xyα猫猫` で一度試した境界より手前に戻り、その境界をまたぐ `猫猫` が見つかる。
- `.. "|" .. "!"` に `|` だけを 1,024 個並べた入力を渡した。リテラル探索の各呼出しで
  一致の末尾まで、見つからなければ探索対象の全長をバイト数として足し合わせた。
  必須リテラルへ飛ぶだけの試作で 523,776、調べ終えた範囲を保持する版で 2,045 だった。
  テストでは入力のバイト数の 2 倍を上限とする。この数は上の計時とは独立した
  探索範囲の長さであり、ハードウェアの読取り量や実行時間の比ではない。
- `script_rule` 30 件、`script_text` 44 件、`script_file_chunks` 30 件、`cli_cps` の
  `host::` 18 件が成功した。`bioc_files::` と対象外のテストは未実行である。
  [区切りのあるログを抽出する例](../../examples/config-file-text/errors.yu)では、
  64 KiB の境界をまたぐ `猫`、本文中の `|` と `ERROR`、不完全な行、CRLF、
  改行のない末尾を一つのファイルに入れた。参照実行とレジスタ機械の出力を
  独立した期待値とも比較した。
- `lean/` で `lake build --wfail Fresh.Rule Yulang.ScreenPublication` と
  `lake env lean --trust=0 -DwarningAsError=true` による上記 4 補題の
  `#print axioms` を実行した。使われた公理は `propext` と `Quot.sound` の範囲である。
  隔離した出力先で `sh Fresh/check.sh` を開始した。最初のビルドは 40 分の制限に達したため、
  完了した成果物を引き継いで同じスクリプトの `lake --no-cache build Fresh --wfail`、
  インポート検査、`lean --trust=0 -DwarningAsError=true Fresh/Audit.lean` を続けた。
  `skip_exhausted_span` 追加後にも同じ手順を実行し、Fresh の 57,246 宣言が
  この 2 公理の範囲に収まった。続いて [Lean の全体ビルドと公理監査](2026-12-26-yumark-publish.md)
  も実行し、`lean/Audit.lean` でも `skip_exhausted_span` の公理は
  `propext` と `Quot.sound` だった。`--rust` と `--jit` の追加照合は未実行である。
