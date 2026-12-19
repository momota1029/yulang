# 直された LaTeX から原稿の変更を求める試作

2026-12-19。[設計](../../design/2026-12-19-yumark-tex.md#書き出した-tex-が直されて返ってきた場合)の実験。
`write_latex` が渡した TeX を共著者が直した場面を想定し、その差分を Yumark の原稿に写す。
本体には取り込んでいない。パッチの基準は `040c559c44`。

## 再現

Python 3.10 以降を使う。TeX の処理系は不要。

```sh
root=$PWD
work=$(mktemp -d)
git clone "$root" "$work/yulang" && cd "$work/yulang" && git checkout 040c559c44
export CARGO_TARGET_DIR="$work/target"
cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang
cp "$work/target/release/yulang" "$work/unpatched"
git apply "$root/notes/verification/2026-12-19-yumark-tex-return/source-marks.patch"
cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang
python3 "$root/notes/verification/2026-12-19-yumark-tex-return/tex_return.py" \
  "$work/target/release/yulang" --check "$work/unpatched"
```

一組の TeX を戻すときは `tex_return.py YULANG 原稿.yu 返ってきた.tex 出力.yu` とする。
原稿と既存のファイルは上書きしない。

## 結果

[原稿](main.yu)から書き出した TeX を一か所ずつ書き換えた 18 例と、
戻せる 10 例を同時に書き換えた 1 例を検査する。

| 変更 | 結果 |
| --- | --- |
| 表題、見出し、段落、箇条書きの項目、脚注の文字 | 原稿に写る |
| `\%`、`\&`、`\$` を含む文 | エスケープを戻して写る |
| 原稿の途中に改行がある段落 | 改行を保って写る |
| `\sqrt{3^{2} + 4^{2}}` の 3 を 5 に変更 | `$sqrt(5^2+4^2)$` になる |
| 段落の後に新しい段落を追加 | 空行を挟んで写る |
| 節の追加、段落の削除、文中への式の追加、`\emph` の追加 | 報告だけ行う |
| `x_{1}^{2} + x_{2}^{2}` の指数を一つ変更 | 原稿のどの 2 か決まらないため報告する |
| `\ending()` や `\unit()` が作った文字 | 呼び出しの行を報告する |
| 前文の用紙指定 | 原稿に対応する範囲がないと報告する |

戻せる 10 例を同時に入れた原稿から書き出し直すと、書き換えた TeX と一致した。
位置の印を除いた出力は、パッチを当てない書き手の出力と一致した。

## 取り込むときに変えること

- 印は出力の文字列に U+E000 から U+E002 を混ぜて運んでいる。本文がこの文字を使うと壊れるため、
  TeX の範囲と原稿の範囲の表を別に返す。
- 原稿の範囲の計算は [origins.rs](../../../crates/yu-core/examples/math_pdf/origins.rs) にもある。
  コメントや箇条書きの字下げを含む文はそちらが扱っており、試作では報告に回る。
- 渡した時点の TeX を保存しておく。試作は手元の原稿から書き出し直すため、
  渡した後に原稿を変えた場合を扱えない。
- コマンドの報告は呼び出しの位置まで。定義の中の文字列の位置は値に残っていない。

## 確かめていないこと

章ごとにファイルを分けた原稿、図表、定理、文献、Beamer の出力、段落の入れ替え、
英文の原稿、長い原稿での時間。検査では TeX を組まず、文字列だけを比べる。
