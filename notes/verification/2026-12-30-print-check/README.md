# 163 段落の組版と初期化式の検査

[計画](plan.md)に従い、[見出しと数式で再利用を広げた版](../2026-12-30-article-edits/README.md)
に残った本文編集の負担を調べた。保存済みのコードは読み込むたびに検査する。
同一原稿を診断用の版で開くと、公開された本体が 1 件、非公開の初期化式が 81,285 件あり、
全件が関数を呼ばずに単一の値を返していた。

[検査](../../../crates/yu-core/src/recursive/branch/image.rs)では初期化式を順に調べる。
その時点で読み取れる大域変数の範囲と、宣言された型、命令列から得た結果の型を照合し、
合格した式だけを後続から参照可能にする。途中で対象外の式や不正な入力に出会うと
元の検査を最初からやり直し、複数の不備がある場合にもエラーの順序を保つ。
公開された本体の検査は毎回行う。

## 計測

各行は i7-12700 の CPU 12 に固定し、予熱後 12 周の実時間の中央値（ms）。
CLI 起動、コンパイル、PDF 出力までを含めた。前は再利用を広げる前、後は今回の検査も入れた版。
[生値](whole-link.csv)、[全行の集計](whole-link.txt)、[同一周での比](paired.txt) を参照。

| 操作 | 前 | 後 | Typst | pdfLaTeX | 前後の比の中央値 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 同じ原稿 | 83.9 | 74.9 | 122.0 | 365.8 | 1.03 |
| 節を追加 | 577.1 | 91.2 | 120.0 | 365.1 | 5.99 |
| 別行数式を追加 | 546.5 | 104.5 | 116.7 | 377.5 | 4.79 |
| 見出し変更 | 568.7 | 104.6 | 122.5 | 381.2 | 5.71 |
| 本文を追加 | 89.7 | 86.8 | 115.3 | 376.2 | 0.98 |
| 本文を削除 | 83.8 | 87.1 | 117.8 | 368.9 | 0.94 |
| 初回保存 | 619.0 | 574.0 | — | — | 1.00 |

ほかの処理が並行し、各版の中央値の比と同じ周の比の中央値には差がある。
節と別行数式の追加はどちらも 12 周とも短縮した。初回保存では 6 周、本文の追加・削除では
各 5 周にとどまった。キャッシュを無効にしたときは検査の変更が働かない。

次に CPU 6 で実行順を 6 通りとも 6 回ずつ使い、保存済みの原稿に対して 3 版を比較した。
[全測定](warm.csv) と [集計](warm.txt) の `base` が元の版、`rows` が再利用の変更、
`link` が今回の検査も加えた版。同じ原稿では `link` が `base` より 21/36 周、
`rows` より 24/36 周速かった。本文追加では順に 25/36 周、24/36 周。
出力の PDF は保存なしの結果と全バイトで一致し、保存ファイルは不変だった。
別に[変更パターン 21 例](../2026-12-30-article-edits/variants.csv)を再実行し、結果の一致を確認した。

Callgrind の命令数は[前の 2 版](../2026-12-30-article-edits/instructions.csv)と
[今回](instructions.csv)の順に、同一原稿で 544,814,407 → 550,463,545 → 536,661,956、
本文追加で 550,575,162 → 557,642,916 → 543,849,058。
無効時は変更前の 1,830,758,434 から 1,834,186,535 に微増した。

## 再現

[比較するソース](versions.sh)は前回と同じ基準版に変更を順に適用して作る。
必要なツールと入力の共通部分は[前回の手順](../2026-12-30-article-edits/README.md)を参照。

```bash
set -eu
e=notes/verification/2026-12-30-print-check
p=notes/verification/2026-12-30-article-edits
d=$(mktemp -d)
ulimit -s 65536
bash "$e/versions.sh" "$d/src"
for name in after print link; do
  CARGO_TARGET_DIR="$d/$name" cargo build --manifest-path "$d/src/$name/Cargo.toml" \
    --release --locked -p yu-core --features syntax,pdf --bin yuami
done
a="$d/after/release/yuami"
b="$d/print/release/yuami"
c="$d/link/release/yuami"
taskset -c 12 python3 -B "$p/edit.py" "$d/article" "$a" "$c" 12 >"$d/whole-link.csv"
python3 -B "$p/edit.py" "$d/whole-link.csv"
python3 -B "$p/paired.py" "$d/whole-link.csv"
taskset -c 6 python3 -B "$e/warm.py" "$d/warm" "$a" "$b" "$c" 6 >"$d/warm.csv"
python3 -B "$e/warm.py" "$d/warm.csv"
taskset -c 8 python3 -B "$p/variants.py" "$c" "$d/variants"
taskset -c 10 python3 -B "$p/count.py" "$d/profile" text,same,off after="$c"
```

## 検査の照合

宣言した型や途中の参照を変えた 2,592 通りで通常の検査と結果を照合した。
`syntax,pdf` のライブラリで再帰実行・文書 231 件、CLI 82 件、再帰実行とイメージ 33 件、
編集セッションから選んだ 4 件が通った。
JIT 版の CLI キャッシュ 12 件、`cargo fmt --check`、
`cargo xtask check-graph`、`cargo check --workspace` も通った。
