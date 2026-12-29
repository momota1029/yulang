# 圧縮列の集計と連続ブロックの読み出し

[範囲のメモ](../ideas/2026-12-26-bioc-coverage.md)に挙げた行列操作の比較。
基点は `0286b8c8977f35409da1675e71c2b47a5f8432e1`。候補のライブラリは
[疎行列](../../lib/std/bioc/sparse.yu)と[遅延行列](../../lib/std/bioc/delayed.yu)だけを差し替えた。
他の注釈・作図機能は計測に含めていない。ここに掲載した `bioc_scans.py` と同時に取り込んだ
`delayed.yu` には後述の修正も含まれる。その版で最初の比較を再実行すると、
`delayed` も修正後の処理を通る。

## 何を減らすか

- 非ゼロ数を `z`、行数を `n`、列数を `p` とする。行ごとの和・平均・行列ベクトル積は
  転置を経由したときと同じ順序で、列を左から走査する。時間は `O(n+p+z)`。
  各行の和と補正を配列に保ち、通常時に転置用の `z` 組の位置と値を作らない。
  補正後の和が有限でない場合には従来のスケーリングに戻るため転置が必要になる。
  列ごとの集計と転置積でも、再計算の要らない列の値の一覧を作らない。
- 疎行列の加算は 2 本の整列済みの列の併合。列数と入力の非ゼロ数の合計に比例する。
  格納領域は入力の非ゼロ数の和を上限に取り、出力時に実際に使った長さに切る。
- 連続ブロックでは高さと幅の検査をまとめる。圧縮列では対象列ごとに開始位置を二分探索し、
  以降は各セルで次の格納位置を一度調べる。普通の遅延行列は行優先で必要な値を一度ずつ読む。
  返すブロックは密行列なので時間、結果の大きさとも読み出した要素数に依存する。
  非連続・重複のある選択は従来の `matrix_block` を使える。

## 同じ数値の出力を比較した計測

WSL2、Linux 6.18.58.1 x86_64、Intel Core i7-12700 の論理 CPU 9 に固定。
Rust 1.100.1、`--release --features syntax`、`CARGO_INCREMENTAL=0`、
`YULANG_CACHE=off`。他のビルドも動作する共有環境。測定用のプロセス内で先に読み込みと型検査を済ませる。
入力の構築、計算、出力の検査を 1 回とし、ウォームアップ 1 組の後に順序を交替して 3 組。
[比較用スクリプト](../../tools/script-time/bioc_scans.py)が整数から計算した正解と毎回照合する。

- 192 行 128 列の圧縮列。16 行ごとに 1 要素、各列 12 個、合計 1,536 個。
  `reduce` は行と列の和、平均、行列ベクトル積と転置積、同じ行列を足した結果の総和。
- `compressed` は同じ圧縮列を 7 行ごと、次に 5 列ごとに分けて総和を求める。
  `delayed` は同じ大きさで位置 `i,j` の値を `i-j` とした遅延行列の同じ計算。

```sh
# 基点と候補の各ツリーで、異なる CARGO_TARGET_DIR を指定する。
CARGO_INCREMENTAL=0 cargo build --locked --offline --release -p yu-core --features syntax --lib --bin yulang
# 両ビルドの release ディレクトリを渡す。
python3 -B tools/script-time/bioc_scans.py "$before" "$after" --cpu 9
```

単位は ms。括弧内は最小値と最大値。出力の µs を換算した。
`copied_items` は VM が報告するコピー項目数で、経過時間の計測後に別途取得した。
メモリの総量やバイト数を表さない。

| 計算 | 基点の中央値（範囲） | 最初の候補の中央値（範囲） | コピー項目数 基点 → 候補 | クロージャ数 基点 → 候補 |
| --- | --- | --- | --- | --- |
| `reduce` | 111.147（110.855–150.469） | 43.018（39.087–44.485） | 3,082 → 10 | 22,157 → 24,400 |
| `compressed` | 362.785（360.762–371.022） | 144.662（134.485–144.770） | 10 → 10 | 59,794 → 59,740 |
| `delayed` | 92.845（92.034–93.877） | 106.337（103.487–111.444） | 10 → 10 | 54,748 → 59,686 |

この入力で圧縮列はそれぞれ 2.58 倍、2.51 倍。個別関数の速度や他の形状にこの倍率を当てはめない。
`delayed` の最初の候補では、行ごとに列範囲を生成したことで約 15% の遅れが出た。
そこで、列番号をブロック単位で生成し、全行で共有するように修正した。
高さ 0 のときは列番号も生成しない。圧縮列をたどる関数は変更していない。

## 遅延行列の修正後

[worker.rs](../../tools/script-time/worker.rs) の `--pair` を使用。同じ修正版の
`Prelude::standard` で 2 本のスクリプトを先にコンパイルし、1 プロセスで組ごとに順序を入れ替えた。
前段の `delayed` の入力と集計関数を共用し、2 個の `say` を単一の組の返却に替えた。

- 基点側は元の `lib/std/bioc/delayed.yu` の `my fold_blocks` から `my validate_selection` の
  直前までと `lib/std/bioc.yu` の `positions` の定義を置き、
  `(fold_blocks true 7 0.0 collect m,fold_blocks false 5 0.0 collect m)` を返す。
- 修正側は `(m.fold_row_blocks 7 0.0 collect,m.fold_col_blocks 5 0.0 collect)` を返す。
  両方とも `(786432.0, 786432.0)` を各回で検査した。

基点の Git オブジェクトと修正後の `release` ディレクトリ（`$after`）から、
同じ組を返す検査用のスクリプトを作れる。

```sh
tmp=$(mktemp -d)
PYTHONPATH=tools/script-time python3 -B - "$after" "$tmp" <<'PY'
import subprocess
import sys
from pathlib import Path
from bioc_scans import examples
from compare import compile_worker

def base(path):
    return subprocess.check_output(["git", "show", "0286b8c897:" + path], text=True)

out = Path(sys.argv[2])
common = next(s for name, s, _ in examples() if name == "delayed").split("say:", 1)[0]
pos = next(s for s in base("lib/std/bioc.yu").splitlines() if s.startswith("our positions("))
src = base("lib/std/bioc/delayed.yu")
old = pos.replace("our ", "my ", 1) + "\n"
old += src[src.index("my fold_blocks "):src.index("my validate_selection ")]
(out / "old.yu").write_text(common + old +
    "(fold_blocks true 7 0.0 collect m,fold_blocks false 5 0.0 collect m)\n")
(out / "new.yu").write_text(common +
    "(m.fold_row_blocks 7 0.0 collect,m.fold_col_blocks 5 0.0 collect)\n")
compile_worker(Path(sys.argv[1]), out / "paired", "worker.rs")
PY
printf '0 1\n1 1\n1 1\n0 1\n0 1\n1 1\n1 1\n0 1\n' |
  YULANG_CACHE=off taskset -c 9 "$tmp/paired" --pair '(786432.0, 786432.0)' "$tmp/old.yu" "$tmp/new.yu"
```

先頭の 1 組を除く 3 組。基点 172.240 ms（154.715–199.062）、修正側 160.475 ms（124.678–172.382）。
範囲が重なり中央値の差も 1 割以内なので、通常の遅延行列の速度差は未確定。
ハーネスが異なるため前表の絶対時間とは比較しない。空の軸を含む動作は回帰テストで別に検査した。

計測プロセスは計数器の動作確認 1、初回比較 6、同一プロセス比較 1 の計 8。
計測用実行ファイルのコンパイルを含めてそれぞれ約 12 秒、32 秒、8 秒、合計約 52 秒。
両版のライブラリのビルドと機能テストは含まない。
