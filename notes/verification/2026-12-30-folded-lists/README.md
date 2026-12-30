# 組で受け取る累積値のリストの再利用

引数の組をただちに分解する場合、呼び出し元で最後の参照を渡しても、
呼び出し先が生の引数と分解後の要素を両方保持していた。リストを更新するたびに
過去の全要素をコピーする原因になっていた。[引数の束縛](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/compile/bindings.rs)
と [組の分解](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/results.rs)
で、型注釈も組全体への別名もない丸括弧の組パターンを分解するとき、引数のスロットを移動する。
デバッガーでは元のスロットを残す。組やリストに他の参照があれば、従来どおり元の値を維持する。
追加する検査は関数のコンパイル時に行う。呼び出しごとの生存判定やキャッシュは追加しない。

## コピー数と出力

[変更前](reference.tsv) と [変更後](rebuilt.tsv) の 14 本で、レジスタ実行と観測付き実行の
出力が一致した。`copied_items` と `reused_lists` は観測付き実行のカウンター。
処理系のメモリ確保やすべてのコピーを網羅する指標ではない。

| 入力 | コピーした要素数の変化 | バッファの再利用回数の変化 |
| --- | ---: | ---: |
| 調整付き指数移動平均 4,096 件 | 8,386,569 → 9 | 9 → 4,104 |
| 同じ計算を取り出した fold | 8,386,560 → 0 | 0 → 4,095 |
| 同じ計算の for | 0 → 0 | 4,095 → 4,095 |
| [1,024 回の追加](cases/plain.yu) | 523,776 → 0 | 0 → 1,023 |
| [同じリストを二つの要素が参照](cases/shared.yu) | 25 → 3 | 0 → 4 |
| [以前のリストが残る場合](cases/keep.yu) | 28 → 28 | 0 → 0 |

0 から 4,095 までの和が 8,386,560 になる。ライブラリ版には入力準備などの 9 要素が残る。
[独立した 7 例の全出力](diff.tsv) は Script とレジスタの通常・観測付きで一致。
元の組を参照するパターンや、引数を一つ渡した関数を複数回使う例も含む。

## 実時間

`c16cc72c7f` からこの変更だけを切り替えた。外部の 2026-12-30 series と prefix の
14 本で、標準の release、`syntax,pdf`、キャッシュ無効、レジスタ実行。起動・コンパイルを除く。
i7-12700 で別ビルドが並行。各プロセスで予熱 3 回。[CPU 12 の 9 回](summary.csv) は
実時間とプロセス時間が大きくずれたため、当該ビルドの CPU 割り当てから外れていた
[CPU 8 でも 11 回](recheck/summary.csv) 計測した。表は後者の実時間の中央値（ms）。
全試行の検算が通った。[初回の生値](runs.csv) と [再計測の生値](recheck/runs.csv) では
`Yuami` が変更前、`OtherYuami` が変更後。壁時計とプロセス時間は ns。
2 回の調整付き指数移動平均の比はそれぞれ 4.87 倍と 4.24 倍。

| 入力 | 変更前 | 変更後 | Python | R | Node | Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| series の調整付き指数移動平均 | 179.873 | 42.445 | 1.584 | 2.546 | 0.341 | 0.049 |
| prefix のライブラリ呼び出し | 168.312 | 38.726 | 1.293 | — | — | — |
| 同じ計算の fold | 175.521 | 37.127 | 1.328 | — | — | — |
| 同じ計算の for | 47.682 | 48.628 | 1.497 | — | — | — |

もともと出力の全コピーがない for に明確な改善は見られない。標準ライブラリの
調整付き指数移動平均では、各ステップで分散・共分散にも使う統計量を更新しており、
平均だけを更新する他言語の計算とは、同じ出力でも実行する算術量が異なる。

## 他の処理と検証範囲

[日常 17 題と変形例](../2026-12-30-everyday/daily.py) は同じ版で計 9,720 出力を検査。
[CPU 16 の 12 周](daily.txt) は他ビルドと競合した。物理計算の変更前でもプロセス別の
中央値が 65–523 ms、変更後は 69–669 ms と幅が大きい。この回の Python 比の幾何平均は
3.29 → 3.99、Node 比は 6.33 → 7.39 と悪化した。
[CPU 8 の 8 周](recheck/daily.txt) では物理計算の変更前は 63–84 ms、変更後は
65–78 ms で、Python 比は 2.96 → 2.93、Node 比は 6.20 → 6.17 だった。
日常処理全体に対する速さの変化は結論を保留する。[初回](exact.csv) と [再計測](second.csv)
に各試行の ns を残した。通常と JIT の関連回帰は延べ 5,657 件通過、14 件無視。
`cargo fmt --check`、`cargo xtask check-graph`、ワークスペースと最小構成の検査も通過した。

## 再現

このディレクトリで実行する。`EVIDENCE` は提供された `yulang-evidence-20261230`、
`V2` は 2026-12-30 v2 の絶対パス。外部入力がなくても `cases` の照合は実行できる。
[入力のハッシュ](inputs.sha256) と [使用した版の展開](versions.sh) を参照。
実際に使用した release ライブラリは各版の依存だけを取り分けた場所に置いた。
新しい独立したビルド先を使う場合も `build.sh` がリンク用の `mimalloc` を一つだけ検出できることを確認する。

```bash
set -euo pipefail
ulimit -s 65536
d=$(mktemp -d)
bash versions.sh "$d/versions"
for version in base take; do
    CARGO_TARGET_DIR="$d/$version" cargo build --locked --release \
        --manifest-path "$d/versions/$version/Cargo.toml" \
        -p yu-core --features syntax,pdf --bin yuami --lib
    bash ../2026-12-29-word-counts/link.sh observe.rs "$d/$version/release" "$d/$version-observe"
    "$d/$version-observe" cases/*.yu
done
base="$d/base/release"
take="$d/take/release"
bash ../2026-12-29-word-counts/link.sh ../2026-12-30-indexed-sums/check.rs "$take" "$d/check"
"$d/check" cases/*.yu
sha256sum -c <(sed "s|  |  $EVIDENCE/|" inputs.sha256)
bash series.sh "$EVIDENCE" "$d/measure" "$base" "$take" 12 final
(
    cd "$d/measure"
    export BIN="$PWD/bin"
    for suite in series prefix; do
        taskset -c 8 python3 -B measure.py "$suite" isolated --cpu 8 --revision final \
            --yu first --second second --samples 11
    done
)
mkdir "$d/recheck"
python3 -B report.py "$d/measure" "$d"
python3 -B report.py "$d/measure" "$d/recheck" isolated
for version in base take; do
    "$d/$version-observe" cases/*.yu "$EVIDENCE"/prefix/*.yu "$EVIDENCE"/series/{smoothed,variance}.yu
done
run=../2026-12-30-everyday/daily.py
taskset -c 16 python3 -B "$run" "$V2" 12 all \
    "base=$base/yuami" "plain=$take/yuami" >"$d/first.csv"
taskset -c 8 python3 -B "$run" "$V2" 8 all \
    "base=$base/yuami" "plain=$take/yuami" >"$d/second.csv"
python3 -B "$run" "$d/first.csv"
python3 -B "$run" "$d/second.csv"
```
