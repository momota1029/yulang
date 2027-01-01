# 標準の組版命令を配布時に生成する

## 測定の目的

型検査済みの標準関数を同梱する場合にも、組版命令の生成と初回の保存に費用がかかる。
配布時の生成でそれがどれだけ減るか、配布物がどれだけ大きくなるかを比較する。
初回が短くなり、原稿を入れ替えても通常のコンパイルと同じ出力になる場合だけ採用する。
原稿が手元にない時点で用意できるものと、現在の原稿から決まるものを分ける。

通常の起動数の上限はユーザーの了承を得て拡大した。空の保存先で、本文だけの原稿と
異なる数式を含む原稿を分ける。各入力で 2 条件を交互に予熱 1 周、本測定 3 周、
合計 16 起動とする。別に書式と不一致時の動作を照合する。

## 配布ビルドが持つもの

対象はネイティブの `syntax,pdf` 付き二段階ビルド。
[標準の構文](../../../crates/yu-core/build/mark_sources.rs)と
[14 通りの import に対する検査結果](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/checkpoint/bundled/image/generate.rs)
（検査用と実行用の計 28 件）は従来から生成していた。
今回、[同じ生成器から呼ぶ処理](../../../crates/yu-core/src/effect/nominal/syntax/script/cache/print/bundled.rs)
で標準の組版命令も生成する。ビルド中には初期化も組版も実行しない。
検査結果の列には空のキーで命令のレコードを追加した。通常の検査結果のキーは空にならない。
[ビルド識別子と内容の照合](../../../crates/yu-core/build/image.rs)を経て埋め込む。
単に `cargo build --release` した版はこのデータを持たない。

```yulang
use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::*
write_article manuscript::get()

...

# Section

Paragraph.
```

3 行目が `ams` または `article` で、複数の段落、節と段落、表題・著者・要旨に続く節と段落の
計 6 通りを用意した。命令への入力にできる範囲で、新しい本文、段落数、見出し、数式を受け取る。
先頭のプログラムは空白を含め一致が必要。書式名の一致だけでは選ばない。

- 対象は通常の保存を許可したファイルからの組版。既存の原稿専用の保存結果が使える場合はそちらが先。
  現原稿を解析してリンクし、今回の数式の文字列も集める。外部ソース、探索、band のある原稿、
  ロックのため全検査が必要な場合などは対象外。
- 埋め込んだレコードは借用して読み飛ばす。先頭が一致する候補だけ、小さな例を最大 3 件解析し、
  構文の投影、依存、機能と入力の形を通常の編集用の判定で照合する。命令の展開と検査は選んだ 1 件だけ。
  入力を再設定できなければ、実行に入る前に通常のコンパイルに戻る。追加のファイル探索は行わない。
- その都度実行するので、引数、フォント、出力先と描画は現在のものを使う。生成済み PDF の共有はない。
  一致時は原稿別の `.yuc` を作らないため、再起動後もこの判定と展開の費用が残る。
  [核の原稿の再束縛](../../../lean/Yulang/ManuscriptEdits.lean)と同じく入力の対応が前提であり、
  この実装と核の対応は未証明。言語の規則は変えていない。

[生成器の記録](records.txt)で命令 6 件の合計は 5,745,800 バイト。
キーと長さの符号化を加えた増分は 5,745,824 バイト。ビルド入力 `standard.headers` 全体は
20,980,566 バイト（識別子とダイジェストの 96 バイトを含む）。
配布アーカイブの圧縮後の増分は測っていない。

## 測定方法

計測時のローカル版は `7c0366dbee` に実装を加えた `a04f590e4b`。
同じソースは `2c2fa85481` に公開履歴の `556507c6e5`、`79c22e815d`、`d84b59313d` の
差分を順に適用すると得られる。公開先の先端には別の組版変更も含まれる。
Linux x86-64 WSL2、Core i7-12700、
rustc 1.100.1、CPU 2 に固定した。起動から PDF 出力を終えて子プロセスが終了するまでを測る。
[前回の比較](../2027-01-01-print-startup/README.md)と同じ
[原稿生成と照合](../2026-12-30-typesetting-costs/pages.py)を使い、
毎周別のパスと表題を与え、各原稿に空の保存先を用意する。OS のファイルキャッシュは消していない。

[各回の値](paired.csv)の `compile` は `YUAMI_CACHE=off` と `YULANG_CACHE=off`、
`embedded` は両方未設定。同じ配布バイナリで、どちらも従来の型検査結果を利用できる。
対照側は原稿ごとの保存費を含まない。従来の配布バイナリで保存まで行う時間とは区別する。

## 初回の結果

予熱を除いた各 3 回の中央値と実時間の範囲。単位は ms。合計 16 起動、ハーネスの経過時間は 36.93 秒。
別のビルドが並行し、測定中に 1 分の負荷平均が 27 を超えた。前回の絶対時間とは直接比較しない。

| 入力 | 通常のコンパイル | 配布時に生成 | 短縮率 | CPU 時間の中央値（通常 → 配布時に生成） |
| --- | ---: | ---: | ---: | ---: |
| 163 段落、4 ページ | 2,862.8（2,497.3〜3,321.6） | 1,026.7（801.7〜1,120.0） | 64% | 1,952.5 → 741.3 |
| 32 段落と 32 式、3 ページ | 3,878.8（3,708.3〜4,012.6） | 867.4（734.5〜1,053.3） | 78% | 2,643.2 → 722.0 |

全組で PDF の SHA-256 が一致し、表題を変えた別の回とは異なった。
`pdftotext -raw` で本文の段落番号、数式内の定数列を照合した。
ページごとの段落数はそれぞれ 36/48/48/31 と 10/14/8。全回で `.yuc` の作成はなかった。
[章を読み込む実例](../../../examples/yumark_article/en/main.yu)は追加の import と外部ソースを含む。
[別の照合](chapters.sh)で通常の保存結果が作られ、保存無効と同じ PDF になることを確かめた
（[出力の指紋と保存量](chapters.txt)）。

この 2 入力では実時間と CPU 時間がともに減った。現在の型検査結果の同梱に加えて、
標準書式のコンパイルを配布時に移す効果がある。型推論だけの短縮量、書式の異なる原稿全般への効果、
他の処理系との差、再利用時の速度はこの比較からは分からない。
外部ライブラリは[別の設計案](../../design/2027-01-01-library-publication.md)に分けた。

## 再現と確認

リポジトリのルートから、新しい出力先を指定する。
依存を取得済みの Cargo、Node.js、Python 3、GNU coreutils、taskset、pdftotext が必要。
[再現スクリプト](replay.sh)は配布ビルド、フォントの準備、[測定](measure.py)、
CLI 検査と実例の照合を行い、一時ビルドを削除する。

```sh
CPU=2 bash notes/verification/2027-01-01-print-sharing/replay.sh /tmp/yuami-first-print
```

手元では以下の各工程を個別に実行した。ビルド先と検査・計測先は作業ごとに分離した。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
export YUAMI_STANDARD_HEADERS="$work/standard.headers"
bash scripts/release/build-checked.sh --bin yulang
cargo test --locked --offline --release -p yu-core --features syntax,pdf --test cli_cps print -- --test-threads=2
cargo test --locked --offline --release -p yu-core --features syntax,pdf --test cli_cps precompiled_articles -- --ignored --test-threads=1
```

ワークスペースの検査は通過。既存の `Fragments::Priced` と `tex_symbols::letter` の未使用警告が残る。
配布ビルドでの CLI 検査では、通常の保存と編集の 3 件、配布時の生成に関する 1 件が通過した。
後者は両書式の 3 通りの入力を入れ替えて TeX と終了状態を照合し、未定義の命令の診断と
独自コードの実行を確認する。

別途、`801d8f7391` に `8513dc249e`、`1070e1703a`、今回の実装差分を載せた作業場所で
同じ release の CLI 検査 4 件が通過。開発用ビルドでも新しい CLI 検査 1 件と、
標準の検査結果の読み出し 6 件が通過した。同じプロファイル・機能で用意した
`YUAMI_STANDARD_HEADERS` を指定し、後者には次を使った。

```sh
CARGO_PROFILE_DEV_DEBUG=0 RUST_MIN_STACK=67108864 cargo test --locked --offline -p yu-core --features syntax,pdf --lib rows::checkpoint::bundled::image::tests:: -- --include-ignored --test-threads=1
```

全テスト、Wasm ターゲット、他 OS、Lean の検証、実際のリリースは行っていない。
