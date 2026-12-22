# 保存済みのプログラムを再実行する費用

2026-12-22〜23。比較元は `892fbbc98f`、[共有の実装](../../../crates/yu-core/src/effect/nominal/syntax/script/cache.rs)
は `cb8c91fb83`、リンクした名前の修正を含む候補は `759e66f525`。
[設計と核の範囲](../../design/2026-12-22-library-checkpoints.md#保存済みのプログラムを-cli-と共有する)
に従い、外部ライブラリ 800 宣言と統計の `.mean` の両方で通常の再実行が中央値で
2 倍以上になり、初回と LS 編集に目立つ回帰がなければ公開する。

## 計測の単位

* 各 CLI 呼出しで新しいプロセスを起動し、ソースの読み取りから出力の回収と終了までを測る。
  同じソースに対する以前の `run`、新しい空のキャッシュでの初回、CLI が用意した命令、
  LS が用意した命令の 4 条件を、順序を交互に変えて比較する。
  `first` は測るたびにまだ存在しない保存先を指定する。OS のページキャッシュは消していない。
  LS はファイルを開いた後に終了させる。二つの共有元には別々のディレクトリを使い、
  元のファイルの inode、更新時刻、長さが変化しないことも調べる。
* 外部は [libraries.py](../2026-12-22-inference-costs/libraries.py) が生成する
  `disk_160.yu`（43 バイト）と `score160.yu`（40,871 バイト）。
  一組 5 宣言を 160 組読み、最後の組の関数を呼ぶ。統計は `05.yu`（45 バイト）で
  `use std::stats::methods::*` に続き `say: [2,3,4].mean` を実行する。
  出力と終了状態を毎回照合する。実行時間の差には変換と検査、起動費用も含まれる。
  ループの各反復や統計演算そのものの加速率はここからは求められない。
* LS は新旧 2 個の実プロセスを使い、通知から、その後に送った範囲外ホバーへの
  応答までの時間と診断を比較する。開くたびに記録を消す。編集中は入力リストの最後の
  値を `6` と元の値の間で交互に変更する。編集通知では記録が不変で、ファイルを
  書き換えた後の保存通知で置き換わることを検査する。ファイル自体を書き換える時間は
  保存通知の測定に入らない。
* 再利用の際は依存ファイルの探索を入口から順に繰り返し、出現ごとの本文をすべて読む。
  費用は候補の数、ファイルの総バイト数、復元する命令の大きさに依存する。
  レジスタ機械の初期化とプログラムの実行は毎回必要になる。
  初回は通常の検査と変換に加えて、保存直前の入力の再確認、認証とファイルの置換がある。

## 通常の実行と編集の計測

各条件で予熱 1 回、計測 12 回。Linux の論理 CPU 8 に固定した。
時間の単位は ms。角括弧内は最小値と最大値で、その前が中央値。
倍率は旧版の経過時間の中央値を再利用時の中央値で割ったもの。

| 入力 | 旧版 | 新版の初回 | CLI の記録から | LS の記録から | 倍率（CLI / LS） |
| --- | ---: | ---: | ---: | ---: | ---: |
| 外部 800 宣言 | 27.586 [25.480–30.154] | 27.962 [26.555–31.684] | 3.203 [2.302–3.875] | 2.997 [2.751–3.294] | 8.61 / 9.20 |
| 統計 `.mean` | 186.228 [179.417–198.622] | 184.569 [176.931–203.933] | 3.424 [2.960–4.185] | 3.305 [2.430–3.714] | 54.40 / 56.34 |

* 外部 800 宣言では、同じ順で子プロセスの CPU 時間の中央値は 26.399、27.076、1.885、1.643。
  CLI と LS が作った記録はどちらも 41,805 バイト。
* 統計 `.mean` では、同じ順で子プロセスの CPU 時間の中央値は 183.565、183.564、2.006、1.914。
  CLI と LS が作った記録はどちらも 23,280 バイト。

初回については旧版、新版で空の保存先、新版で共有を無効化した場合の 3 条件を
別に測った。6 通りの実行順を 2 巡した。右端は各周で初回を旧版、無効時で
それぞれ割った比の中央値。

| 入力 | 旧版 | 新版の初回 | 新版で無効 | 各周の比（初回 / 旧版、初回 / 無効） |
| --- | ---: | ---: | ---: | ---: |
| 外部 800 宣言 | 26.931 [25.585–29.697] | 27.462 [26.442–30.860] | 26.138 [23.811–29.983] | 1.023、1.039 |
| 統計 `.mean` | 186.646 [174.730–203.180] | 182.707 [176.255–214.293] | 187.178 [171.744–194.240] | 0.994、1.000 |

LS は各通知について、経過時間と CPU 時間の両方を比較した。

| 入力と通知 | 旧版 | 新版 | CPU 時間の中央値（旧 / 新） | 常駐量の中央値 MiB（旧 / 新） |
| --- | ---: | ---: | ---: | ---: |
| 外部 800 宣言 `didOpen` | 32.602 [30.206–39.896] | 32.721 [32.057–40.163] | 32.373 / 32.536 | 24.492 / 24.996 |
| 外部 800 宣言 `didChange` | 6.059 [4.624–7.489] | 6.475 [4.940–8.233] | 5.925 / 6.287 | 25.340 / 25.691 |
| 外部 800 宣言 `didSave` | 6.915 [5.683–9.083] | 3.244 [2.795–3.905] | 6.793 / 3.073 | 25.340 / 25.691 |
| 統計 `.mean` `didOpen` | 203.133 [175.396–213.900] | 218.324 [187.399–239.325] | 202.821 / 218.001 | 55.066 / 56.180 |
| 統計 `.mean` `didChange` | 76.161 [70.909–83.464] | 72.629 [69.167–76.066] | 75.945 / 72.440 | 55.066 / 56.180 |
| 統計 `.mean` `didSave` | 79.164 [72.251–93.509] | 72.030 [67.258–79.919] | 78.951 / 71.793 | 55.066 / 56.180 |

通常実行、編集、初回の順に 6.52、10.93、8.35 秒、計 25.80 秒。
子プロセスは予熱と LS を含めて 110、4、78、計 192 個。

### 開くときの追加費用

上の記録では統計を開く時間の中央値が 15.191 ms 増えた。毎回空の保存先を使う
条件と、既に記録があるときの差を切り分けた。4 個の LS を使い、毎回ファイルを開き、
一度編集してから保存せずに閉じる。空の保存先では毎回新しい記録を作り、既存の記録は
別の CLI で用意しておく。各回で実行順を一つずつずらした。

| 入力と通知 | 旧版 | 新版で空 | 新版で既存 | 新版で無効 |
| --- | ---: | ---: | ---: | ---: |
| 外部 800 宣言 `didOpen` | 33.172 [30.090–36.429] | 33.186 [30.769–38.085] | 33.870 [29.627–36.893] | 33.960 [29.395–36.744] |
| 外部 800 宣言 `didChange` | 7.147 [6.678–8.474] | 6.731 [6.483–8.434] | 7.204 [6.275–8.822] | 7.239 [6.323–9.057] |
| 統計 `.mean` `didOpen` | 187.164 [177.685–205.237] | 189.802 [183.585–215.573] | 182.373 [166.305–206.099] | 183.564 [168.012–202.518] |
| 統計 `.mean` `didChange` | 75.731 [68.821–89.242] | 73.297 [67.819–86.926] | 69.910 [65.547–84.255] | 74.925 [69.660–96.546] |

開くときに記録を作る費用は残る。同じ回の「空 / 無効」の比の中央値は外部で
0.996、統計で 1.044。「空 / 旧版」はそれぞれ 1.011 と 1.018 だった。
この追試は 10 子プロセス、16.96 秒。4 種類の計測で計 202 子プロセス、42.76 秒。

### 判定

外部と統計の両方で、どちらの共有元を使っても再実行は目標の 2 倍を超えた。
通常 CLI の初回は外部で 0.376 ms 増え、統計で 1.659 ms 減った。
続けて編集した場合の応答は外部で 0.416 ms 増え、統計で 3.532 ms 減った。
追試の初回編集では両者とも短く、保存も両者で短くなった。
この範囲では初回実行と編集に目立つ回帰はないと判断した。
WSL2 の共有ホストで観測した範囲であり、開く時間の増分には幅がある。
他の OS や繰り返し入力が変わる処理で同じ倍率を見込むことはできない。

利用者の承認を得て通常の計測枠を拡張した。上記とは別に、保存した命令を
調べる位置と LS の保存処理を選ぶため、試作段階で同じ 2 入力を使った。
リンク後、解析後、解析前での照合を試し、最終的に依存先の選択を再現できる
記録を解析前に調べる形にした。保存のたびに索引も再構築した初期版では、
統計の保存が旧版の 82.492 ms から 99.864 ms に延びた。
このため最後の正常な編集の構文とリンク結果を保存通知まで保持した。
試作は予熱 1 回、3、7、12 回の計測を組み合わせた 9 回のスクリプト実行で、
子プロセス計 422 個、計 91.41 秒。別に CPU 時間のサンプリングに 2 起動、約 1 秒を使った。

## 正しさの照合

[verify.py](verify.py) は個々の入力を旧版、初回、CLI からの再利用、
LS で開いた後、LS で編集・保存した後に渡す。終了コード、標準出力、標準エラーを
全バイト比較する。記録が生成されたときにそのまま使えるかを確かめる。
編集通知だけでは、既にディスクと同じ内容でも記録を作らない。
右の 3 列は再利用できた本数で、初期化後に実行時エラーを返す例も含む。

| 入力 | 本数 | 正常終了 | エラー終了 | CLI | LS で開く | LS で保存 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 外部ライブラリ | 8 | 7 | 1 | 7 | 7 | 7 |
| 小さな対照例 | 8 | 8 | 0 | 4 | 4 | 4 |
| 境界例 | 86 | 52 | 34 | 56 | 56 | 56 |
| 統計ガイド | 130 | 130 | 0 | 130 | 130 | 130 |
| 統計メソッドの組 | 67 | 67 | 0 | 67 | 67 | 67 |
| `examples/stats/*.yu` | 58 | 56 | 2 | 55 | 55 | 55 |
| 数値照合から記録した入力 | 795 | 795 | 0 | 794 | 794 | 794 |
| IV・パネル分析・MCMC の追加例 | 10 | 10 | 0 | 10 | 10 | 10 |
| 継続などの計測入力 | 11 | 11 | 0 | 0 | 0 | 0 |
| 同じ 11 本にインラインモジュールを追加 | 11 | 10 | 1 | 6 | 6 | 6 |

数値照合の 795 本中、`ucb.csv` と `sprays.csv` を読む 1 本は保存対象外である。
追加分の 10 本はすべて保存対象になった。

[継続などの計測入力](../../../tools/continuations/cps/workloads)には、
初期化時に出力するモジュールを先頭に加えた版も用意した。その版では
`count`、`fib`、`fmap`、`lists`、`pending`、`search` が保存対象になった。
`branch`、`mshot`、`reenter`、`state` は従来 VM で実行した。
`loop` では新旧とも `my $acc` の箇所で `Unsupported(IdentifierPattern)` が出た。
元の 11 本はすべて正常終了した。

`iris.yu` と `airquality.yu` は引数なしで入力パスを要求した。R から出力した CSV
を指定した実行も旧版と一致した。`fit.yu` を含めファイルを読むこの 3 本は保存対象外。
未使用の関数の型エラー、同じ長さと更新時刻の本文の変更、後から加わる別候補、
インラインモジュール、別の実体へのリンクの付け替え、破損・切り詰め・失われた鍵、
競合する最初の書き手、深さ制限とその前の出力を別に検査した。
[CLI テスト](../../../crates/yu-core/tests/cli_cps/cache.rs) の新規例では
[式の結合規則](../../../spec/01-lexical.md)に従って引数を `f (x+1)` と明示した。
従来の期待値は変更していない。

* 通常の release、デバッグ、実験機能付きビルドで同じ保存先と入力を順に使った。
  ビルドの変更で記録を置き換え、同じビルドでの再実行と `YULANG_CACHE=off` では
  置き換えなかった。共有を切る設定と記録の削除は別の操作である。
* [storage.py](storage.py) で 128 個の入口を用意し、LS で開くのと並行して
  2 種類の CLI から 384 回実行した。使用中の枠は 54 個だった（上限 64、パスに依存）。
  逆順に再実行しても出力の取り違えはなかった。時計を読む例でも記録が増減しなかった。
* Unix で `umask 002` を明示すると、テスト側が作ったルートがグループ書き込み可に
  なり、当初 2 件で書き込みを拒否した。テスト用に所有者限定のルートを作るようにし、
  共有可能な権限へ変更した場合の読み書きの拒否も検査した。CLI 7 件、保存領域 3 件、
  配布用の LS と CLI の疎通検査がこの設定で通った。
* LS は 764 操作と 3,811 照会の応答、ガイドとメソッド合わせて 591 版の診断、
  意味トークンと文書シンボルを旧版と照合した。別の外部ライブラリを読み込む
  `wrapper.yu` では 256 版の後の常駐量が旧版 28.33 MiB、新版 28.48 MiB、
  文書を閉じた後が 27.52 と 27.68 MiB。統計の組を大きく切り替えたときの
  プロセスの最大常駐量は 787.09 と 797.05 MiB に達した。
* 保存直前に依存先でエラーを発生・解消させ、定義の変更と新しい別候補の出現も試した。
  解析の失敗では最後の有効な記録を置き換えず、CLI はその古い記録を使わなかった。
  配布物から取り出した LS と CLI で、日本語、空白、`#` などを含むパス、
  CRLF の改行、絵文字の後の UTF-16 位置を指定する部分編集を組み合わせた。
  保存後の `.mean` の結果は `3.0` から `4.0` に変わった。
* 統計の数値検査では R、追加の R パッケージ、NumPy、SciPy、statsmodels、
  scikit-learn、mpmath 等との照合 12,598 件が通った。statsmodels は設計行列の
  ランク不足の警告を 1 件出した。さらに linearmodels の操作変数法 32 件と
  パネル分析 16 件、ArviZ の MCMC 診断 40 件が通り、合計 12,686 件。
  公開値 1,105、型とロール 133、76 モジュールのガイド検査と、
  800 メソッドの関数との照合も通った。
* 旧版との `check --types-full` の照合は正常終了 1,555 件、エラー終了 406 件。
  すべて終了コードと両出力が一致した。数値の組み合わせを変えた 512 例と 720 例も
  全件がレジスタ機械を選び、従来 VM との相違はなかった。
* 整形、依存関係、ワークスペースと Playground の Wasm 向けの検査が通った。
  `yu-core` の release の単体テストと 33 本の結合テストは 2,376 件成功。
  既定で除外される計測 13 件は実行していない。LS 5 件、Playground 10 件、
  Yumark セッション 4 件、通常 CLI の実行器選択と共有 57 件、入力 12 件、
  PDF 3 件、テスト実行 4 件も通った。フォントを要する PDF テストは別に指定した。
* Linux の配布用アーカイブでインストール前後の実行、LS から CLI への引き継ぎ、
  日本語ブログと英語記事の組版、アンインストールが通った。VSIX の内容検査と拡張の
  テスト 6 件が通り、VSIX とアーカイブに含まれる LS もバイト単位で一致した。
* [削除の検査](../../../scripts/uninstall-smoke.py)では旧版の保存先を別に設定した。
  当初のアンインストーラーでは削除を指定しても、OS ごとの保存先に新しい記録と鍵が残った。
  修正後は通常のアンインストールでは記録を保持し、削除を指定したときに旧版の
  キャッシュと新しい記録を削除した。別の場所へのリンクと同階層のファイルを使って
  Linux で対象の範囲を確認した。Windows PowerShell 5.1 では一時ディレクトリに
  模擬した記録と鍵を置き、通常の削除、明示した削除とその再実行、同階層のファイルの
  保持を確認した。
* [最新版の選択](../../../scripts/install-smoke.py)も配布物で検査する。
  版の指定を省いた場合、公開済み 14 件の一覧をシェル版は改行に依存して読み落とし、
  Windows PowerShell 5.1 は配列全体に対して公開条件を判定していた。
  修正後はオブジェクト内のフィールド順と整形に依存せず、どちらも当時の `v0.2.0-preview.4` を選んだ。
  さらに下書き、旧版、プレビューを含む整形済みと 1 行の一覧を与え、
  選んだ URL とチェックサムの検査を通してインストールした。
  手元では Linux の実アーカイブと、Windows PowerShell 5.1 での模擬 ZIP を使った。
* [実行器の比較](dispatch.py) では、1,845 本を各版の従来 VM と照合した。
  標準出力とエラーの相違はどちらの版でも 0 件だった。旧版でレジスタ機械 1,472 本、
  従来 VM 49 本、実行前の拒否 324 本。新版では順に 1,473、48、324 本となり、
  選択が変わったのは下の分散分析の例だけだった。
* CLI 429 回の新旧照合では正常終了 364 件、エラー終了 65 件が一致した。
  通常実行のほか、深さ 0、1、2、3、4、8、16、32、`--print-roots`、
  `--host`、`--experimental-cps`、CSV 引数、型表示を含む。

## リンクした名前の解決

数値照合のうち `nested_f_test` の結果を `my last = …` で束縛し、
`say: last.sum_sq` と書く例は、旧版では従来 VM に回っていた。
`say: last` とすると旧版のレジスタ機械は `Runtime(InvalidImage)` で停止した。
型検査が宣言を選んでも、リンク時の名前の読み取りが識別子のトークンだけを受け取り、
nullfix のトークンを見落としていた。

[変換](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/compile/expr.rs)
で nullfix にも同じ宣言の探索を適用した。旧版では `last`、`next`、`redo`、
対照名を使った 37 例のうち、レジスタ機械を選んだ 32 例中 21 例で VM と差が出た。
[回帰例](../../../crates/yu-core/tests/cli_cps/linked.rs) 4 本を足した新版では
36 例がレジスタ機械で実行でき、5 例が両実行系で検査エラーになり、差は 0 件だった。
元の統計の例とその変形 18 本はすべてレジスタ機械で VM と一致した。
結果を丸ごと表示する場合、初回と再実行の 436 バイトが旧版の `--print-roots` の
ルート表示より前の出力と一致した。ループ内で 3 操作を使った例も初回と再利用時に
順に `0`、`1`、`3`、`6` を表示した。

小さな再現例を示す。修正後は `7` が出力される。

```yulang
mod library:
    pub score x = x+2
my last = 7
say: last
```

## 対応範囲

保存対象はモジュールをリンクし、全体を実行前に検査できたファイルの
レジスタ命令である。モジュールを持たない単独のファイルはこの記録を使わない。
一部が変わった入力について、CLI が別の版から個別の関数を復元する仕組みは含まれない。
LS は編集中の文書の宣言検査結果をメモリ内で別に再利用する。CLI の記録からは
診断やホバーを復元しない。未保存の内容は書き出さない。保存済みの本文はローカルの
記録に含まれ、同じアカウントが読める。保存先、上限と無効化方法は
[README](../../../README.ja.md#保存したプログラムを繰り返し実行する)に記した。

Lean では [CheckedImage](../../../lean/Yulang/ModuleInterfaceCache.lean) が
入力の完全な一致と記録の有効性を仮定し、現在のホストでの応答について通常検査との
一致を扱う。`lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
[Lean CI](../../../.github/workflows/lean.yml) の実行例 24 本が通った。
`publish_valid`、`dispatch_exact` と `RegisterCalls.linked_read` の監査はいずれも `propext` のみ。
ソースからの変換、Rust の符号化・復元や入力照合の網羅性、ファイル操作は証明に含まれない。

## 再現手順

Linux 6.18.58.1（WSL2）、Core i7-12700、Rust 1.100.1、Python 3.14.4。
統計の比較には R 4.5.2（boot、MASS、nlme、nnet、nortest、survival）、
NumPy 2.5.5、SciPy 1.18.1、pandas 3.1.2、statsmodels 0.15.0、
scikit-learn 1.10.0、mpmath 1.4.1、linearmodels 7.1、arviz-stats 1.4.0 を使用した。

新旧を別々の作業ツリーに用意する。以下はそれぞれのルートで実行する。
`out` には各版の保存先（下の `old` と `new`）、`CARGO_TARGET_DIR` には
作業用のビルド先を絶対パスで指定する。計測には配布と同じ機能の `cli` を使う。
`cps_compare` と実験用の `yulang` は実行器の選択と実験オプションの照合用である。

```bash
mkdir -p "$out"
cargo build --release --locked -p yu-core -p yulang-lsp \
  --features yu-core/syntax,yu-core/pdf --bin yulang --bin yulang-lsp
cp "$CARGO_TARGET_DIR/release/yulang" "$out/cli"
cp "$CARGO_TARGET_DIR/release/yulang-lsp" "$out/yulang-lsp"
cargo build --release --locked -p yu-core --features cps-experiment \
  --example cps_compare --lib --bin yulang
cp "$CARGO_TARGET_DIR/release/examples/cps_compare" "$out/cps_compare"
cp "$CARGO_TARGET_DIR/release/yulang" "$out/yulang"
```

以下は新版のルートで、`old` と `new` を先に設定する。両スクリプトはテスト用の
ディレクトリに独立の保存先を作る。`measure.py` は計測中の入出力を複製した
ファイルに限定する。実機で空いている論理 CPU に合わせて `taskset` を調整する。

```bash
d=$(mktemp -d)
p=notes/verification/2026-12-22-inference-costs
q=notes/verification/2026-12-22-shared-images
export XDG_CACHE_HOME="$d/cache" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
ulimit -s 65536
python3 -B notes/verification/2026-12-22-cps-stats.py collect "$d/inputs"
python3 -B "$p/cases.py" generate "$d"
for mode in run edit cold open; do
  taskset -c 8 timeout 300 python3 -Bu "$q/measure.py" "$mode" "$old" "$new" \
    "$d/user/disk_160.yu" "$d/inputs/small/05.yu" -n 12
done
timeout 2100 python3 -Bu "$q/verify.py" "$old" "$new" "$d" \
  user inputs/small adversary inputs/guide inputs/batches examples
for kind in bare linked; do
  mkdir -p "$d/continuations/$kind"
  for input in tools/continuations/cps/workloads/*.yu; do
    {
      if test "$kind" = linked; then
        printf 'mod sample:\n    pub seed = {say "seed"; 1}\nsay sample::seed\n'
      fi
      cat "$input"
    } >"$d/continuations/$kind/$(basename "$input")"
  done
done
timeout 170 python3 -Bu "$q/verify.py" "$old" "$new" "$d" continuations/bare continuations/linked
"$new/cps_compare" --coverage "$d"/continuations/linked/*.yu
timeout 300 python3 -Bu "$p/lsp.py" "$old/yulang-lsp" "$new/yulang-lsp"
timeout 900 python3 -Bu "$p/lsp.py" --statistics "$d/inputs" "$old/yulang-lsp" "$new/yulang-lsp"
timeout 300 python3 -Bu "$p/lsp.py" --retention "$d/user/wrapper.yu" "$old/yulang-lsp" "$new/yulang-lsp"
python3 -B tools/stats/check_guide.py "$new/cli"
python3 -B tools/stats/check_methods.py "$new/cli"
```

数値照合では[入力を記録する短いスクリプト](../2026-12-22-cps-stats.md#再現条件)
の `record` を `$d/record` に作り、実行可能にする。今回は `YU_CLI` に通常の新版を渡す。
引数で CSV を渡す実行と、標準入力に渡したソースの再実行を区別する。
後者で作業ディレクトリから読む 2 ファイルは
[元の比較](../../../tools/stats/check_responses.py)と同じ方法で出力する。

```bash
mkdir "$d/numeric"
export YU_INPUTS="$d/numeric" YU_CLI="$new/cli"
timeout 2400 python3 -Bu tools/stats/compare.py "$d/record" \
  --r-packages --statsmodels --grid --sklearn --mpmath
script="$PWD/$q/verify.py"
(
  cd "$d/numeric"
  Rscript --vanilla -e 'a <- as.data.frame(datasets::UCBAdmissions)
  d <- subset(a,Admit=="Admitted",select=c(Gender,Dept,Freq))
  d$n <- d$Freq + a$Freq[a$Admit=="Rejected"]
  write.csv(d,"ucb.csv",row.names=FALSE)
  write.csv(datasets::InsectSprays,"sprays.csv",row.names=FALSE)'
  timeout 4200 python3 -Bu "$script" "$old" "$new" "$d" numeric
)
mkdir "$d/more"
PYTHONPATH=tools/stats YU_INPUTS="$d/more" python3 -Bu - "$d/record" <<'PY'
from compare import Suite, linearmodels_iv, linearmodels_panel, arviz_diagnostics
from pathlib import Path
import sys
suite = Suite(Path(sys.argv[1]).resolve())
for group in (linearmodels_iv, linearmodels_panel, arviz_diagnostics):
    group(suite)
print(suite.count)
PY
timeout 720 python3 -Bu "$q/verify.py" "$old" "$new" "$d" more
PYTHONPATH=tools/census python3 -B - "$d" <<'PY'
import sys
from check_types_census import extract
extract(sys.argv[1], migrated=True)
PY
Rscript --vanilla -e 'd <- commandArgs(TRUE)[1]
write.csv(datasets::iris, file.path(d,"iris.csv"), row.names=FALSE)
write.csv(datasets::airquality, file.path(d,"air.csv"), row.names=FALSE)' "$d"
for mode in types commands; do
  python3 -Bu "$p/cases.py" "$mode" "$d" "$old" "$new"
done
timeout 2500 python3 -Bu "$q/dispatch.py" "$d" "$old" "$new"
python3 -Bu notes/verification/2026-12-22-cps-promotions.py "$new/cps_compare"
```

Rust 側では `YUMARK_FONTS` に配布用の OpenType ファイルを置いたディレクトリを指定した。
release の 33 本の対象名とコマンドは[前回の検証記録](../2026-12-22-inference-costs/README.md)
の `tests`、`args` の配列と同じである。ビルドは最大 4 並列、テストは最大 2 並列。
手元の結合テストでは `RUST_MIN_STACK=33554432` を指定した。

```bash
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo check --locked -p yu-playground --target wasm32-unknown-unknown
cargo test --locked -p yulang-lsp -- --test-threads=2
cargo test --locked -p yu-playground --lib -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test yumark_session \
  -- --include-ignored --test-threads=1
cargo test --locked -p yu-core --features syntax,pdf \
  --test cli_input --test cli_pdf --test cli_test_runner --test cli_cps -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test cli_pdf -- --ignored --test-threads=1
(
  umask 002
  cargo test --locked -p yu-core --features syntax,pdf --lib -- script::cache::
  cargo test --locked -p yu-core --features syntax,pdf --test cli_cps cache::
  python3 -B scripts/lsp-smoke.py "$new/yulang-lsp" "$new/cli"
)
cargo build --locked -p yu-core --features syntax,pdf --bin yulang
mkdir "$d/other"
ln -s "$CARGO_TARGET_DIR/debug/yulang" "$d/other/cli"
timeout 240 python3 -Bu "$q/storage.py" "$new" "$d/other"
python3 -B scripts/lsp-smoke.py "$new/yulang-lsp" "$new/cli"
python3 -B scripts/uninstall-smoke.py "$new/cli"
scripts/package-release.sh --version 0.2.0-preview.5 --target x86_64-unknown-linux-gnu \
  --binary "$new/cli" --lsp "$new/yulang-lsp" --out "$d/dist"
timeout 270 scripts/release-smoke.sh "$d/dist/yulang-x86_64-unknown-linux-gnu.tar.gz"
```
