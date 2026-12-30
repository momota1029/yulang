# 標準モジュールを開いたまま関数を編集する場合の推論

2026-12-30。比較元は `ad27293ce75eda9a20048bc48924d81b442332b4`。
[適用条件](../../design/2026-12-22-library-checkpoints.md)に従い、初期化前の
検査結果から独立した標準モジュールを復元できる場合に、入口の関数をまとめて検査し直す。
対象の編集が速くなるかと、従来の全体復元にも余分な費用が生じるかを調べる。

位置と依存先の照合は定義数と待ち先数に、呼出先の照合は残す呼出数と辞書の大きさに応じた
費用がかかる。入口の項目を除く際に決定表を複製し、各位置から所属する木の根をたどる。
入口の依存グラフ、初期化、保留中の検査、末尾の式、エディタの索引は当回の入力から処理する。
初回や不一致時は通常の全体検査を行う。

## 方法

Linux / WSL、Intel Core i7-12700、CPU 2、rustc 1.100.1、release、
`syntax,pdf`、mimalloc、`YUAMI_CACHE=off`。同居するビルドがある。
版ごとに一つのプロセスを使い、各文書の先頭で新しい `Session` を作る。
1 を含む初回の検査を予熱とし、2、3、4 へ書き換える 3 組の実行順を交互に変える。
ファイルの読み取り後から `Session::analyze` が返るまでの時間を測り、
計時外で問題がないこととシリアライズした解析結果の一致を検査する。

- `expression` は `use std::bioc::missing::*` と末尾の `say 1`。全体を復元できる対照例。
- `function` は同じインポートで `my bump x=x+1` を編集する。
- `recursive` は同じインポートで相互再帰する二関数の終了時の値を変更する。
- `stats` は `use std::stats::*` で関数内の `mean [1,n,1]` を編集する。
- `pcatools` は [実例](../../../examples/bioc/pcatools.yu) の初期化式の `threshold=0.1` を変える。

## 結果

後続の編集にかかった時間を ms の中央値と最小〜最大で示す。各回の値は
[計時記録](samples.csv) に含めた。

| 文書 | バイト | 変更前 | 変更後 |
| --- | ---: | ---: | ---: |
| expression | 32 | 98.30（95.89〜106.48） | 92.20（91.70〜101.71） |
| function | 52 | 326.19（323.71〜362.13） | 109.79（95.92〜115.35） |
| recursive | 84 | 321.11（298.30〜328.08） | 93.52（91.45〜98.90） |
| stats | 49 | 76.36（66.46〜78.46） | 32.62（32.35〜35.67） |
| pcatools | 1,264 | 418.60（406.79〜613.40） | 427.93（328.89〜439.93） |

関数本体を変える 3 例はそれぞれ全 3 組で短縮した。末尾の式だけの編集と
PCAtools は変化の向きが揃わず、今回の標本数で差を判定できない。
予熱を含む 20 組で解析結果は一致した。計測対象は 2 プロセス、起動から終了まで
10.39 秒。全ケースを通した最大常駐量は変更前 83,436 KiB、変更後 70,616 KiB。
初回のコスト、個々の文書の常駐量、CLI の起動や他の入力の速度には一般化しない。

## 再現手順

変更後のリポジトリのルートで実行する。両版とも同じ依存ライブラリを使う。

```bash
set -eu
p=notes/verification/2026-12-30-editor-groups
d=$(mktemp -d)
git worktree add --detach "$d/base" ad27293ce75eda9a20048bc48924d81b442332b4
export CARGO_TARGET_DIR="$d/release" CARGO_BUILD_JOBS=5
(cd "$d/base" && cargo build --locked --release -p yu-core --lib --features syntax,pdf)
cp "$CARGO_TARGET_DIR/release/libyu_core.rlib" "$d/libbaseline.rlib"
bash "$p/link.sh" "$CARGO_TARGET_DIR" "$d/libbaseline.rlib" "$d/baseline"
cargo build --locked --release -p yu-core --lib --features syntax,pdf
bash "$p/link.sh" "$CARGO_TARGET_DIR" "$CARGO_TARGET_DIR/release/libyu_core.rlib" "$d/final"
python3 -B "$p/compare.py" 2 "$d/baseline" "$d/final" > "$d/samples.csv"
python3 -B "$p/compare.py" "$d/samples.csv"
git worktree remove "$d/base"
```
