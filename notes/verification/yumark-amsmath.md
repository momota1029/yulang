# 分数と二項係数の寸法を比較する

2026-12-19。対象は [Yumark の数式](yumark-amsmath-fractions.yu) と
[対応する LaTeX の式](yumark-amsmath-fractions.tex)。どちらも STIX Two Math の
同じファイルを 10 pt で使う。LuaLaTeX と amsmath はこの比較にだけ使う。

## 再現

リポジトリ直下で実行する。LuaLaTeX、unicode-math、amsmath、STIX Two Math を必要とする。

```sh
work=$(mktemp -d)
lualatex --output-directory="$work" --no-shell-escape --halt-on-error \
  --interaction=nonstopmode notes/verification/yumark-amsmath-fractions.tex
STIX_MATH="$(kpsewhich STIXTwoMath-Regular.otf)" \
  AMS_LOG="$work/yumark-amsmath-fractions.log" \
  cargo test --locked -p yu-core --features pdf,syntax --example math_pdf \
  compare_amsmath_boxes -- --ignored --nocapture
```

LaTeX 側は `\hbox` の幅、ベースラインより上の高さ、下の深さをログに書く。
[比較用テスト](../../crates/yu-core/examples/math_pdf/comparison.rs)は
Yulang の標準ライブラリで組んだ箱の同じ三量を、各 1/1000 em から pt に換算する。
単独の `$…$` は段落全体を占めると別行になるため、行内の三例には本文を添えた。
全 14 例、42 個の差の絶対値を個別に 0.02 pt 以下とする。

| 式 | Yumark 幅 / 高さ / 深さ（pt） | LuaLaTeX 幅 / 高さ / 深さ（pt） |
|---|---|---|
| `dfrac(1,2)`、別行の `frac(1,2)`、行内の `dfrac(1,2)` | 7.35 / 12.79 / 6.40 | 7.34999 / 12.79 / 6.40 |
| `tfrac(1,2)`、行内の `frac(1,2)` | 6.07 / 10.52 / 5.85 | 6.068 / 10.51901 / 5.85 |
| `dbinom(1,2)` | 15.33 / 15.70 / 10.54 | 15.33 / 15.70 / 10.54001 |
| `tbinom(1,2)` | 11.29 / 9.37 / 3.85 | 11.288 / 9.369 / 3.85 |
| 別行の `binom(n,k)` | 16.03 / 15.70 / 10.54 | 16.03 / 15.70 / 10.54001 |
| `tbinom(n,k)`、行内の `binom(n,k)` | 12.20 / 8.51 / 3.95 | 12.198 / 8.51 / 3.94801 |
| `dfrac(1,binom(4,2))` | 13.97 / 12.79 / 12.50 | 13.96799 / 12.79 / 12.50 |
| `dfrac(x,y)` | 7.99 / 11.19 / 8.60 | 7.98999 / 11.18999 / 8.59999 |
| `tfrac(x,y)` | 6.85 / 9.47 / 7.38 | 6.845 / 9.46901 / 7.376 |
| `dfrac(1+2,3)` | 23.94 / 12.84 / 6.53 | 23.94432 / 12.84 / 6.53 |

最大差は `tfrac(x,y)` の幅で 0.005 pt。比較はページへの配置前で終わる。
字形ごとの座標、画素、別の書体や字号、式番号、本文の行送りは比較の範囲外である。

## 配置と回帰の境界

- [typeset](../../lib/std/yumark/typeset.yu) では、分数線を上下の広い方の幅に合わせ、
  左右の空きを各 1.2 pt とした。10 pt では各 120/1000 em に相当する。二項係数は書体の上下の移動量と最小間隔を使う。
  括弧を選ぶ高さの目安は別行 2400、行内 1010（1/1000 em）。他の組み合わせでの検算は残る。
- [書体データ](../../crates/yu-core/examples/math_pdf/measure.rs)から添字用字形も取得する。
  分数以外の添字にも及ぶ。アクセントと伸長字形の既存の表を連続させたまま、
  その後に二項係数の寸法と添字用の番号を置く。次の検査では旧原稿の積分の上下付き、
  アクセントの取り付け位置、根号と行列も確認する。

```sh
cargo build --locked --release -p yu-core --features pdf,syntax --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
python3 -B tools/census/yumark_math_pdf.py "$bin" \
  "$(kpsewhich Asana-Math.otf)" "$(kpsewhich STIXTwoMath-Regular.otf)"
python3 -B tools/census/yumark_mixed_pdf.py "$bin" \
  "$(kpsewhich Asana-Math.otf)" "$(kpsewhich ipaexm.ttf)"
```

[Lean の `stack_clearance`](../../lean/Yulang/BoxPlacement.lean) は不足量を二分して足すと
上下の箱に必要な間隔が取れることを自然数で扱う。字形の選択、書体データの読み取りや
Rust と Yulang の処理全体、他の組版系との一致を証明するものではない。

## 数式軸を中心に置く括弧

2026-12-19。[18 式の原稿](yumark-fences.yu)と
[対応する `\left` と `\right` の原稿](yumark-fences.tex)を Latin Modern Math と STIX Two Math で組んだ。
最初の 16 式が 10 pt、最後の 2 式が 20 pt。小さい文字で組む行内の分数、
上下の添字、二重の括弧、角括弧、絶対値、組み立てが必要な高さの分数を含む。

| 書体と式 | Yumark 幅 / 高さ / 深さ（pt） | LuaLaTeX 幅 / 高さ / 深さ（pt） |
| --- | --- | --- |
| Latin Modern、行内 `(1/2)` | 15.54 / 8.59 / 3.47 | 15.543 / 8.588 / 3.47 |
| Latin Modern、別行 `(x^2)` | 18.70 / 8.28 / 2.97 | 18.703 / 8.278 / 2.97 |
| STIX、別行 `(1/2)` | 16.35 / 12.79 / 6.95 | 16.34999 / 12.79 / 6.95 |
| STIX、別行 `abs(1/2)` | 12.69 / 12.79 / 6.61 | 12.68999 / 12.79 / 6.61752 |
| Latin Modern、20 pt `(dfrac(1,dfrac(1,2)))` | 49.80 / 45.88 / 38.38 | 49.79999 / 45.88 / 38.38 |
| STIX、同じ 20 pt の式 | 34.06 / 44.72 / 36.90 | 34.05997 / 44.72002 / 36.90001 |

10 pt の両書体の最大絶対差は変更前の 2.97999 pt から 0.00752 pt に縮まった。
20 pt では入れ子の分数の幅に 4.8 pt の差が残ったため、
分数線の両側に置く空の区切り記号の幅も
[LaTeX の 1.2 pt](https://github.com/latex3/latex2e/blob/main/base/ltplain.dtx#L880-L881)
に合わせた。最後の 2 式は 5 pt の許容幅が効く大きさで、最大差は 0.00003 pt。
36 組の箱、108 個の値をそれぞれ許容差 0.02 pt で検査する。印刷後の画素や文字間の空きは比較に含めない。

```sh
work=$(mktemp -d)
lualatex --output-directory="$work" --no-shell-escape --halt-on-error --interaction=nonstopmode \
  --jobname=lm notes/verification/yumark-fences.tex
lualatex --output-directory="$work" --no-shell-escape --halt-on-error --interaction=nonstopmode \
  --jobname=stix '\def\stix{1}\input{notes/verification/yumark-fences.tex}'
STIX_MATH="$(kpsewhich STIXTwoMath-Regular.otf)" \
  LM_MATH="$(kpsewhich latinmodern-math.otf)" FENCE_LOGS="$work" \
  cargo test --locked -p yu-core --features pdf,syntax --example math_pdf \
  compare_left_right_boxes -- --ignored --nocapture
```
