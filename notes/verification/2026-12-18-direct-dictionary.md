# 文字列の辞書を直接適用したときのコンパイル時間

2026-12-18。基準は `6527f9eca6`、比較対象は `f03444a3ea`。
[設計と核の範囲](../design/2026-12-18-direct-dictionary.md)を参照。

## 判断と費用

100 段落で同じ 3 メソッドを 600 回適用する。これまで本体のグラフ解決は
宣言ごとに一度で、辞書の選択と環境の構築は呼び出しごとに必要だった。
文字列の引数、リテラル、加算だけで型が閉じる本体は、最初の要求で演算木を作り、
引数を差し込んで命令を生成する。描画先ごとに 3 枠を遅延初期化する。
本体の記憶量は構文の大きさに比例し、命令生成は引き続き各適用の演算数に比例する。
この経路を残す判断のため、実際のコンパイル全体で効果を調べた。

描画した穴なし数式の単独の式では後続の制約生成も省く。通常の原稿では同じ
コンパイル中だけ構文ノードから文字列への表を持つ。差分の原稿は既存の入力位置を使う。
数式の計算、効果を伴う紙面用メソッド、VM の実行や組版の時間は個別に測っていない。
[文書値の仕様](../../spec/yumark.md)に従い、描画先の各分岐は実行前に検査する。

## 測定

Core i7-12700、WSL2 Linux x86-64、Rust 1.100.1、release、論理 CPU 6。
今回の辞書の比較は両版の予熱を各 1 回、本測定を 3 組、計 8 起動、1.63 秒。
下表は ms、中央値と最小〜最大。差分は各プロセスで原稿を 3 回編集した中央値を
1 標本とした。各版で各入力のバイト数と `control_words()` の値は同じだった。

| 入力 | 基準 | 変更後 |
| --- | ---: | ---: |
| 文字列 100 段落、2,182 バイト | 7.334（7.071〜7.561） | 6.426（6.337〜6.696） |
| 別行式 100 個、70,891 バイト、初回 | 164.745（160.537〜174.846） | 163.416（157.026〜174.905） |
| 同原稿、第 51 式の編集 | 1.412（1.287〜1.596） | 1.552（1.377〜1.640） |
| 比較用の通常の束縛 1,000 個、26,720 バイト | 13.219（12.985〜13.225） | 13.710（13.622〜13.781） |
| 標準環境の初期化 | 1.240（1.175〜1.408） | 1.247（1.229〜1.289） |

文字列の例では全組で短縮し、中央値の差は約 12.4% だったため直接適用を残した。
数式原稿の初回と編集後の範囲はそれぞれ重なる。編集後は中央値が約 0.14 ms 増えた。
通常の束縛は 3 組とも遅く、中央値で約 3.7% 増えた。この例には原稿も描画用の
辞書もない。原因は切り分けておらず、処理系全体での改善は確認できない。

### 再現手順

各版で次のコマンドを使い、比較用ディレクトリ `$out` に基準を `before`、
変更後を `after` としてリンクする。ビルド先は専用の `CARGO_TARGET_DIR` とする。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --example math_pdf
python3 -B tools/census/inference_time/compile_scripts.py --link "$CARGO_TARGET_DIR" "$out/$name"
```

[compile_scripts.rs](../../tools/census/inference_time/compile_scripts.rs) に渡す入力を作る。

```sh
python3 - "$out/text.yu" <<'PY'
from pathlib import Path
import sys
head = Path("notes/verification/2026-12-16-type-sharing/quotation.yu").read_text().split("my eq =")[0]
Path(sys.argv[1]).write_text(head + '''struct blocks 'b {items:list 'b}
impl RenderBlock html (blocks str):
    type effects = []
    our f.render_block xs = xs.items.join ""
my eq = "eq"
say ((html {tag:0,}).render (manuscript::get()))
...
''' + "\n\n".join([r"前\eq;後"] * 100))
PY
for name in before after after before before after after before; do
    taskset -c 6 "$out/$name" 1 notes/verification/yumark-math-script.yu "$out/text.yu"
done
```

## 検査

- `cargo test --locked -p yu-core --features syntax,pdf --lib -- direct_members only_whole_constant`
  で新規 2 件が通過。括弧で一般経路に通した場合と VM の画像、引数を繰り返す出力、
  埋め込みの副作用を照合した。2 回の描画で本体構築 3 回、適用 12 回。
  通常と差分の両方で、穴を含む式を残し穴なし 2 箇所だけ後続検査を省くことも確認した。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace` が通過。
  `timeout 360 cargo test --locked -j4 -p yu-core --features syntax,pdf --lib --tests -- --test-threads=3`
  は 1,987 件通過、失敗 0 件、既定で除外 12 件。
- 下記の 18 回の編集について差分実行と新規実行の PDF、位置情報、診断を照合した。
  エラー時の直前の PDF の保持も検査した。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
  [Lean CI](../../.github/workflows/lean.yml) の実行例 24 本が通過。
  公理監査は Yulang 141,939 宣言と SpecExamples 41 宣言。
  `Yulang.DirectDictionary.exact` の依存は `propext` と `Quot.sound`。
  本体の小さなモデルでの一致を扱い、Rust の直接適用全体との対応は未証明。

```sh
python3 -B tools/census/yumark_session.py "$CARGO_TARGET_DIR/release/examples/math_pdf" \
  "$(kpsewhich STIXTwoMath-Regular.otf)" "$(kpsewhich HaranoAjiMincho-Regular.otf)" \
  "$(kpsewhich HaranoAjiGothic-Medium.otf)"
```
