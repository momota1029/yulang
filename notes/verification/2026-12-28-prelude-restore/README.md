# 標準ライブラリの構文木を復元するときの一時領域

## 参照される要素をビルド時に区別する

[計画](plan.md)の短い入力と組版を、[名前表と公開名](../2026-12-28-local-names/README.md)
の `labels` を基準に比べた。変更は `c68cbe0c8b`。ビルド時に同じ構文木をまとめる規則、
Rowan の緑の木、通常の構文解析、ユーザーの保存イメージはそのまま使う。

標準ライブラリの埋め込み用 `.cst` は、トークンとノードを後順に定義し、
先に現れた同じ部分を参照する。従来は全定義を表に置き、子を使うたびに
添字から取り出して複製していた。新しい復元では子そのものをスタックから
順に取り出す。ビルド段階で後続の参照が見つかった定義だけに印を付け、
元の定義順に詰めた表にも残す。参照時にはその表から既存の要素を複製する。
見出しに表の長さと最大スタック深さを入れた。

印に 1 ビットを使うため、長さが 7 以上、あるいは参照添字が 32,767 以上なら
続く 16 ビットの語を使い、65,535 以上は明示的に 32 ビットで書く。
種類の幅は従来と同じ 10 ビット。ホストと対象のポインタ幅には依存しない。

| 対象 | 実測 |
| --- | ---: |
| ファイル数 | 231 |
| トークン定義 / ノード定義 | 52,802 / 373,656 |
| 後方参照数 | 554,973 |
| 全ファイルの定義表の総要素数 | 426,458 → 78,300（−81.64%） |
| 1 ファイルでのスタックの最大深さ | 1,628 |
| 埋め込み用の総バイト数 | 2,003,946 → 2,043,840（+1.99%） |

代償は埋め込みデータの 39,894 バイト増とビルド時の一時領域である。
表の要素数の差を RSS の変化に換算することはできない。

[モデル](Stack.lean)は添字の列とその参照先を積んだ列で、末尾の子を
取り出す順序、古い参照の保持、印付きの定義だけを数える添字を扱う。
どの参照にも印が付いていることと復号の対応は別の条件である。
`lake env lean --trust=0 -DwarningAsError=true` で検査し、表示した定理の
依存は `propext` と `Quot.sound` の範囲内。Rust 実装全体の証明にはならない。

## 復元だけを比べる

Linux x86-64（WSL2、Core i7-12700、Ubuntu 26.04.1）、Rust 1.100.1、
`--release`、mimalloc と Rowan をそろえた。[実行プログラム](probe.rs)は
ファイル読み出しと復元後の破棄を計時外に置き、全 231 ファイルの復元を 1 組とする。
旧形式で復元した木と元のテキスト、各候補で復元した木の一致を検査した。
新形式はほかに[独立した変換](dense.py)の出力と Rust による出力を全件比較した。

[Callgrind の記録](ir.csv)では、最初の同一バイナリ内で `before` が 167,166,560 命令、
子の範囲を変えた `slice` が 163,159,547、領域を概算した `room` が 192,304,562、
全定義の表を残して子を直接積む `direct` が 170,409,106 だった。
`room` を `dense` に入れ替えたビルドでは `before` も 194,466,474 に動いた。
以降の 3 ビルドで `dense` は毎回同じ実行ファイル内の `before` より約 19% 少なかった。
異なるバイナリをまたいだこの差を、一般のコンパイル時間の短縮率には使わない。

[最初の各版 4 回](time.csv)は単独の試行の幅が広かったため、順序と CPU 時間を確認した。
論理 CPU 8 に固定し、各 1 回の予熱と 24 回の測定を行った。4 組ごとに
各実行位置と前後の順序対をそろえ、組を保った 4 回単位の再標本化 5,000 回で、
中央値の比の増減の 2.5–97.5 パーセンタイルを求めた。

| 記録 | 区間 | 変更前 ms | dense ms | 短縮 | 比の増減 | 再標本化の区間 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| [schedstat](scheduled.csv) | 経過 | 26.176 | 20.763 | 24/24 | −20.68% | −26.02% 〜 −12.33% |
| [スレッド時計](thread.csv) | 経過 | 21.238 | 16.366 | 24/24 | −22.94% | −23.21% 〜 −21.02% |
| 同上 | CPU | 21.240 | 16.369 | 24/24 | −22.94% | −23.21% 〜 −21.02% |

`/proc/thread-self/schedstat` は CPU 時間の増分が約 4 ms 単位に集中したため、
次のビルドは `CLOCK_THREAD_CPUTIME_ID` で測った。経過時間の直前と直後に時計を読む
費用も CPU 時間には含まれる。ホストは共有しており、2 系列の絶対値も異なった。

## 短いプログラムと PDF 出力

[対照入力](dense-controls.jsonl)ではプロセス全体の命令数が `local7` −1.81%、
`prefix7` −1.60%、`local64` −1.50%、`flat` −0.86%、`shadow` −0.49%。
[原稿の計数](dense.jsonl)では、`math_pdf --flow` の復元は格子路で 29 回、
花とグラフで 27 回。コンパイルの 3 区間の合計と PDF 出力全体は別に集計した。

| 原稿 | 復元の命令数 | コンパイル 3 区間 | プロセス全体 | コンパイルの累積要求バイトの差 | 再確保回数の差 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 格子路 | 21,172,850 → 15,997,904 | −0.33% | −0.26% | −1,436,005 | −261 |
| 花とグラフ | 21,734,240 → 16,387,016 | −0.38% | −0.34% | −1,542,117 | −246 |

コンパイル本体の命令数はそれぞれ +0.05% と +0.03%。確保回数の差は +107 と −62。
計測区間のピーク増分と保持量には変化がなかった。
復元単体の短縮から PDF 出力全体の実時間の変化は判断できない。

## 検証と再現

- 旧版のソースに復元の変更を適用したものと、組版の変更を含む先端の
  両方で、通常解析との一致、独自の標準環境のエラー、共有された子の同一性、
  UTF-8、長さと参照が広くなる境界の 5 テストが通った。
- [組版引数](../2026-12-28-print-fields/README.md)と合わせた開発版で、
  `syntax,pdf` を付けた選択範囲のライブラリ 610 件、VM 関連の統合テスト 144 件、
  CLI 関連 2,798 件、組版 113 件が成功し、15 件が無視された。生成したレジスタと
  コレクタの検査データにも差はなかった。`cargo fmt --check`、
  `cargo xtask check-graph`、`cargo check --workspace` と
  `yu-core` の既定機能なしの `cargo check` が通った。全テストの列挙ではない。
- `21d79ff74b` で変更された `yumark_layout3` を取り込む前後の Rust の差分は
  一致し、同作例の 39 テストが通った。

```bash
e=notes/verification/2026-12-28-prelude-restore
m=notes/verification/2026-12-28-vm-operands
l=notes/verification/2026-12-28-local-names
(cd lean && lake env lean --trust=0 -DwarningAsError=true "../$e/Stack.lean")
w=$(mktemp -d)
for v in before dense; do
    bash "$e/source.sh" "$v" "$w/$v"
done
bash "$m/compare.sh" "$w" dense
bash "$l/controls.sh" "$w" dense
bash "$e/probe.sh" "$w"
cargo test -p yu-core --features syntax,pdf --lib -- syntax::prelude::packed::
```

[復元の実験](probe.sh)は最初の 4 方式、`dense` を入れた版、スケジューラの
記録付き、スレッド時計付きの順に組み立てる。保存した時間の再集計は
`python3 -B "$e/results.py" "$e"` で行える。実測ではビルドと計測を
個別に行い、原稿と `shadow` の基準は先の実験から引き継いだため、
上記の再現手順では基準を作る分だけ起動数が増える。
[計時](meter.tsv)は 41 起動、103.87 秒。ビルドと正誤の検査は別に行った。

## 組版の追加検査

`cargo check -p yu-core --no-default-features --features syntax --bin yuami` と
`cargo test -p yu-core --no-default-features --test union_image` も通った（後者 10 件）。
前者では `typeset/tex_symbols.rs` の `letter` が未使用という警告があった。

`math_pdf` のテストは[再現手順](../yumark-amsmath.md)の
`AMS_LOG`、`FENCE_LOGS`、`LM_MATH`、`STIX_MATH`、および
本文フォントを含む `YUMARK_FONTS` と `YUMARK_LIST_FONT`
（HaranoAjiMincho-Regular.otf）を指定した。`lualatex --no-shell-escape`
による分数・括弧のログとの比較を含め 257 件が成功した。

```bash
export RUST_MIN_STACK=33554432
cargo test --locked -j1 -p yu-core --features syntax,pdf --example math_pdf -- \
    --test-threads=2 --include-ignored comparison:: measure:: session::
cargo test --locked -j1 -p yu-core --features syntax,pdf --example math_pdf -- \
    --test-threads=2 --include-ignored --skip comparison:: --skip measure:: --skip session::
```

最初の既定スタックの実行では `html::a_composite_caption_is_one_focus_stop_and_a_plain_folio_has_none`
がスタックを使い切った。変更前の `21d79ff74b` でも同じテストを単独で再現し、
`math_pdf` の実行スレッドと同じ 32 MiB を指定すると両版で通った。
このテストの既定スタックでの失敗は残る。
