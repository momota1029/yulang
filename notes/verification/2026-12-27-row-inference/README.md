# 行の型推論で繰り返す複製と伝播

YuMark の 2 原稿で、型推論の `Driver::solve_with` が実行した命令数は 3.55%、3.97% 減った。
特に候補を試すためのグラフ複製が約 38%、エフェクトの伝播が約 22–24% 減った。
コンパイル本体の命令数では 1.36%、1.44% の削減に相当する。

既定設定でのコンパイル時間の中央値は「花とグラフ」で 0.89% 増、「格子路」で 6.82% 減。
格子路は 6 組とも短縮したが、巨大ページを無効にした補足測定では中央値が 0.79% 増えた。
編集の中央値も設定で方向が変わった。今回の採用根拠は命令数と原稿の累計確保量の削減で、
入力や設定をまたぐ実時間の短縮は確認できていない。

## 対象と判断

[前回の計測](../2026-12-27-inference-graph/)で `Driver::solve_with` がコンパイル本体の命令の約 36–38% を占めた。
全宣言の検査、候補を試す順序、各候補の独立性を保ち、行のグラフ内部で繰り返す処理を減らした。
構文木は両版とも Rowan。入力は `examples/yumark_graphics/main.yu`（3,240 バイト）と
`examples/yumark_paths/main.yu`（3,890 バイト）、および 1,024 関数の編集例を固定した。

- [グラフの複製](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/ports.rs)では、
  空の辺列を直接作り、非空なら使用中の部分だけをスライスから複製する。順序と重複を保ち、辺は複製先が所有する。
  ポート数と辺数の和に比例する。解放済みのバッファを再利用する範囲は同じ。
- [エフェクト](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/routes.rs)と
  [レコードの欠落項目](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/width.rs)の伝播で、
  同じキーの探索中は割り当てたビットを使い続ける。最初の 32 キーの記録に行またはポートごとに計 4 バイトを取り、
  33 番目以降は従来通り訪問済みの組を集合で管理する。循環や変換があっても各組からの展開は一度。
  異なるキーごとに同じ辺を通る可能性は残る。必須項目が一つで伝播先が空のときは、
  項目を追加するまで元の集合を共有する。上書きによる遮蔽の判定は共有の前に行う。
- [配列などの型の照合](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/arrays.rs)では、
  ポートが増えなくなった段階で前後の辺と制約を番号で引く。分岐と合流には既存の `Edges` と `Lists` を使う。
  数値ベクトル・行列は双方向に一致を求め、リテラルだけでは入力に配列を要求しない。
  ポート数 P と対象辺数 E に対して一時領域は O(P + E)。リストのみなら従来通り省略する。
  対象が疎でも表の初期化と最終検査が全ポートに及ぶ点はコストになる。
  この処理を含む `align_products` の削減幅は 0.38–0.56% と小さく、個別の変更の寄与は分離していない。

## 命令数

[記録](profile.jsonl)は Callgrind の Ir。CPU 12 に固定し、各原稿・各版で予熱なしの別プロセス 1 回。
`math_pdf --timings --flow` で PDF を作成した。各関数は `callgrind_annotate` の該当関数本体の行から
呼び出し先を含む値を読んだ。内訳は入れ子で、合計できない。インライン化で計上先が変わり得る。
PDF 作成全体は `PROGRAM TOTALS`。PDF 作成時間の比較はしていない。

| 原稿 | 対象 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | `Graph::snapshot` | 18,816,224 | 11,688,491 | -37.88% |
| 花とグラフ | `Graph::align_products` | 105,258,478 | 104,857,796 | -0.38% |
| 花とグラフ | `width::Width::finish` | 22,463,542 | 20,029,726 | -10.83% |
| 花とグラフ | `Graph::propagate` | 21,049,614 | 16,449,014 | -21.86% |
| 花とグラフ | `Graph::solve` | 202,590,405 | 191,284,967 | -5.58% |
| 花とグラフ | `Driver::solve_with` | 419,377,595 | 404,507,791 | -3.55% |
| 花とグラフ | `Prelude::compile_body` | 1,100,013,541 | 1,085,081,120 | -1.36% |
| 花とグラフ | PDF 作成全体 | 1,398,073,998 | 1,383,410,411 | -1.05% |
| 格子路 | `Graph::snapshot` | 21,745,660 | 13,423,617 | -38.27% |
| 格子路 | `Graph::align_products` | 123,724,726 | 123,030,334 | -0.56% |
| 格子路 | `width::Width::finish` | 24,730,256 | 22,187,855 | -10.28% |
| 格子路 | `Graph::propagate` | 24,837,898 | 18,951,173 | -23.70% |
| 格子路 | `Graph::solve` | 236,292,156 | 222,308,556 | -5.92% |
| 格子路 | `Driver::solve_with` | 447,129,024 | 429,374,802 | -3.97% |
| 格子路 | `Prelude::compile_body` | 1,232,033,925 | 1,214,329,068 | -1.44% |
| 格子路 | PDF 作成全体 | 1,739,493,243 | 1,722,142,314 | -1.00% |

## コンパイル中のメモリ

[各プロセスの記録](memory.jsonl)から、既定設定で 3 組の中央値と最小–最大を示す。一致した値は 1 個だけ記した。
原稿は標準環境の準備後からコンパイル結果を返すまで、編集は初回検査の後から編集結果を返すまでを計数した。
Rust のグローバルアロケータで確保と再確保を数え、累計要求量には再確保後のサイズを加えた。
ピークと終了時の増分は開始時の生存バイト数を引いた。最大 RSS は GNU time が記録したプロセス全体の値で、
計数範囲外の処理やアロケータが保持するページも含む。

| 対象 | 計測値 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,217,475 (1,217,400–1,217,583) | 1,212,132 (1,211,795–1,212,134) | -0.44% |
| 花とグラフ | 累計要求量 (B) | 201,018,868 (201,012,662–201,026,288) | 199,844,108 (199,843,940–199,848,024) | -0.58% |
| 花とグラフ | ピークの増分 (B) | 46,379,875 | 46,379,875 | +0.00% |
| 花とグラフ | 終了時の増分 (B) | 27,227,264 | 27,227,264 | +0.00% |
| 花とグラフ | 最大 RSS (KiB) | 110,248 (109,976–110,484) | 102,104 (101,836–102,124) | -7.39% |
| 格子路 | 確保と再確保の回数 | 1,354,373 (1,354,352–1,354,474) | 1,346,635 (1,346,410–1,346,765) | -0.57% |
| 格子路 | 累計要求量 (B) | 243,338,290 (243,337,446–243,345,633) | 241,934,477 (241,926,172–241,936,925) | -0.58% |
| 格子路 | ピークの増分 (B) | 59,325,639 | 59,325,639 | +0.00% |
| 格子路 | 終了時の増分 (B) | 35,786,343 | 35,786,343 | +0.00% |
| 格子路 | 最大 RSS (KiB) | 132,740 (126,084–132,828) | 132,872 (132,844–133,008) | +0.10% |
| 編集 | 確保と再確保の回数 | 2,738 | 2,739 | +0.04% |
| 編集 | 累計要求量 (B) | 697,827 | 697,847 | +0.00% |
| 編集 | ピークの増分 (B) | 376,652 | 376,652 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 35,460 (35,444–35,792) | 35,444 (35,384–35,692) | -0.05% |

原稿の確保と再確保は中央値で 5,343 回、7,738 回減り、累計要求量はともに 0.58% 減った。
計数範囲のピークと終了時の生存量は同じで、最大 RSS の低下は「花とグラフ」だけで観測した。
編集は確保が 1 回、累計要求量が 20 バイト増えた。

## 実時間

[時間の全記録](times.jsonl)の単位は ns。表は ms で、各版の中央値（最小–最大）、丸め前の中央値どうしの変化率、
同じ組の差（新版 − 旧版）の中央値、新版が短かった組数を示す。組ごとに先に動かす版を入れ替えた。
1 系列は旧版から始める 1 組のプロセスと、新版から始める 1 組のプロセスを使う。
各プロセスで 1 回予熱（`sample=0`）後に 3 回計測し、計 6 組を得た。
THP は mimalloc の透過的な巨大ページの設定。既定では `MIMALLOC_ALLOW_THP` を環境から外し、無効では `0` を渡した。

原稿は [コンパイル](../2026-12-27-manuscript-compile/compile.rs)の `compile_with_math_literals` だけを測った。
標準環境の準備、実行、フォント処理、HTML・PDF の生成は含まない。
[編集](../2026-12-27-rowan-comparison/edit.rs)は毎回新しいセッションを作り、1,024 関数の原文を検査してから
`f512` の直前に `our extra y = false` と改行を挿入した。再解析 59 バイト、既存 1,024 件を再利用、新規 1 件を解いた。
初回検査と編集の計測区間を分け、型、再利用統計、実行結果を計測範囲外で照合した。

| THP | 処理 | 旧版 | 新版 | 変化率 | 組の差 | 短縮 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 既定 | 花とグラフ | 163.003 (154.737–211.357) | 164.462 (159.301–312.352) | +0.89% | +7.023 | 2/6 |
| 既定 | 花とグラフ ユーザー CPU | 155.375 (151.335–167.814) | 157.505 (144.331–163.991) | +1.37% | -2.028 | 3/6 |
| 既定 | 花とグラフ システム CPU | 1.673 (0.000–55.922) | 7.711 (0.000–148.346) | +360.91% | +7.711 | 1/6 |
| 既定 | 格子路 | 192.703 (171.097–209.421) | 179.554 (162.089–190.741) | -6.82% | -10.611 | 6/6 |
| 既定 | 格子路 ユーザー CPU | 176.445 (167.108–191.115) | 175.485 (156.408–186.561) | -0.54% | -6.850 | 5/6 |
| 既定 | 格子路 システム CPU | 6.030 (0.021–19.749) | 6.067 (0.000–11.960) | +0.61% | -1.916 | 3/6 |
| 既定 | 編集 | 0.354 (0.319–0.435) | 0.373 (0.305–0.521) | +5.23% | -0.019 | 4/6 |
| 既定 | 編集前の初回検査 | 9.299 (9.098–11.131) | 9.649 (8.799–9.931) | +3.77% | +0.243 | 2/6 |
| 無効 | 花とグラフ | 170.575 (159.329–199.993) | 172.818 (166.073–191.318) | +1.31% | +0.615 | 2/6 |
| 無効 | 花とグラフ ユーザー CPU | 166.582 (159.283–187.935) | 165.492 (158.646–183.145) | -0.65% | -1.657 | 3/6 |
| 無効 | 花とグラフ システム CPU | 5.849 (0.000–12.000) | 8.058 (0.000–16.212) | +37.77% | +0.037 | 3/6 |
| 無効 | 格子路 | 179.724 (169.710–201.037) | 181.149 (166.490–195.111) | +0.79% | -2.681 | 4/6 |
| 無効 | 格子路 ユーザー CPU | 173.078 (169.538–177.372) | 166.977 (153.254–182.902) | -3.53% | -6.101 | 5/6 |
| 無効 | 格子路 システム CPU | 6.209 (0.085–23.656) | 5.931 (0.000–36.228) | -4.47% | +5.775 | 3/6 |
| 無効 | 編集 | 0.443 (0.373–0.543) | 0.408 (0.333–0.426) | -7.86% | -0.033 | 5/6 |
| 無効 | 編集前の初回検査 | 9.944 (9.541–10.690) | 9.944 (9.383–10.224) | +0.00% | -0.427 | 4/6 |

## 比較条件

基準は `e43bbc95c1`。並行作業を比較から外すため、同じ基準に `6ff14303d6..7fd442b59c` の
`crates/yu-core/src` の差分を載せて再現できるようにした。計測後に加えた 2 件のテスト以外の変更は同じ。
実時間とメモリは CPU 8 に固定し、各測定系列の開始前に CPU 8 と 9 の負荷が下がるのを待った。
既定設定でシステム CPU 時間が最大 148 ms に達したので、巨大ページの設定を変えて再度実時間を調べた。
いずれの系列も全標本を残した。

命令計測、時間計測、確保計数を分離し、原稿と編集の結果を別プロセスで比較するため、了承済みの拡張枠内で
155 起動、計時 600 秒を上限とした。実績は 67 起動（Callgrind 4、Python 3、時間計測の子 24、
メモリ計測の子 18 と GNU time 18）、計時合計 70.913 秒。
ビルド、正しさの検査、負荷待ち、集計は含めない。計測データには時間の系列番号 `trial=1`、
メモリの組番号 `sample=1..3` と `thp=default` を付けた。

## 回帰検査

計測用の両版で、143 入力の構文木イベント 344,542 件、診断 87 件、回復 64 件を含む出力がバイト単位で一致し、
位置のテスト 3 件も成功した。型や診断範囲を含む 8 ケース、連続編集の受理と棄却各 192 件、
編集後の実行結果、両原稿のコンパイル結果、HTML、PDF が一致した。
`tools/census/yumark_graphics.py` で小数の座標、スコープ、ラベル、更新と回復を検査した。

[照合用スクリプト](compare_families.py)は両版から `resolve_families` の本体を取り出して、
必要なフィールドだけを持つグラフで比較する。3 ポートの初期状態 6³ 通り（未定、リスト、配列、リテラル、
ベクトル、行列）、異なるポート間の有向辺の部分集合 64 通り、各ポートが入力か、列として使われるかの
組合せ 64 通りの積を取った。884,736 件すべてで成否が一致し、成功 235,712 件は
コンテナの種類と全ポートの `array_required` も一致した。失敗 649,024 件の作業途中の状態は比較しない。
この有限の比較は任意のグラフでの同値性を証明するものではない。

公開用 `7fd442b59c` で、下記の単体テスト 430 件、`script_rows` 1,094 件、
その他の結合テスト 35 組 920 件に成功した。合計 2,444 件成功、失敗 0 件、無視 15 件。
複製後の独立性、数値型の合流、32 キーを超える伝播、変換の循環と最初のラベルも対象とした。
書式、依存関係、ワークスペースおよび既定機能を外した `yu-core` のチェックに成功した。
ワークスペース全体のテストと Lean のビルドは実施していない。

```bash
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 YULANG_CACHE=off
check_script() {
  cargo test --offline --locked -p yu-core --features syntax,pdf --no-fail-fast "$@" --test-threads=2
}
check_script --lib -- recursive::branch:: recursive::graph:: script::effects:: script::rows:: script::bindings:: script::word_tests:: script::tree_tests::
check_script --test script_rows --
check_script --test recursive --test recursive_case --test script_apply --test script_blocks \
  --test script_bind --test script_handler_state --test script_operation_callbacks --test script_resumed_hygiene \
  --test script_escape --test script_order --test script_nested_columns --test script_aliases \
  --test script_errors --test junction --test callbacks --test script_shape_diagnostics \
  --test script_partial_annotations --test script_patterns --test script_pairs --test script_ranked_fields \
  --test script_reference_annotations --test script_stored_arrows --test script_lists --test script_list_ports \
  --test script_list_view --test script_poly --test script_weak --test script_casts \
  --test script_choice --test script_handlers --test script_families --test script_modules \
  --test yumark_chapters --test typeset --test script_incremental --
cargo fmt --check
cargo xtask check-graph
cargo check --offline --workspace --locked
cargo check --offline --locked -p yu-core --no-default-features
```

## 再現手順

検証記録を含むコミットのルートで Bash、Rust 1.100.1、Python 3.14.4、GNU time、binutils、Valgrind 3.26.0、TeX Live を使う。
実測機は Core i7-12700、WSL2（Linux 6.18.58.1 x86_64）、release、mimalloc。
実測では新版を作るときに旧版のビルド先を複製し、`cargo clean --release -p yu-core` の後に再ビルドした。
以下では空のビルド先から作る。比較用ツールは両版を Rowan にリンクする。
実行後は作業用の差分だけを外し、各作業ツリーを `git worktree remove` で取り外せる。

```bash
set -eu -o pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-27-row-inference)
n=notes/verification/2026-12-27-rowan-comparison
w=$(mktemp -d)
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
sed '/then tree=yu_index_tree; fi/d' "$n/link.sh" > "$w/link.sh"
git worktree add --detach "$w/before" e43bbc95c1
git worktree add --detach "$w/after" e43bbc95c1
git diff --binary 6ff14303d6 7fd442b59c -- crates/yu-core/src | git -C "$w/after" apply
cd "$w/before"
for version in before after; do
  (cd "$w/$version" && CARGO_TARGET_DIR="$w/target-$version" cargo build -j 5 \
    --release --locked -p yu-core --features syntax,pdf --example math_pdf)
  bash "$w/link.sh" "$w" "$version"
  "$w/positions-$version"
  for test in cst inspect series; do
    "$w/$test-$version" > "$w/$version.$test"
    cmp "$w/before.$test" "$w/$version.$test"
  done
  echo "$version" | "$w/edit-$version" "$w/edit-$version.report" > /dev/null
  cmp "$w/edit-before.report" "$w/edit-$version.report"
  for task in graphics paths; do
    src="examples/yumark_$task/main.yu"
    dest="$w/$task-$version"
    exe="$w/target-$version/release/examples/math_pdf"
    "$exe" --flow "$src" "$dest.pdf"
    "$exe" --html "$src" "$dest.html"
    echo "$version" | "$w/compile-$version" "$src" "$dest.report" > /dev/null
    for ext in pdf html report; do cmp "$w/$task-before.$ext" "$dest.$ext"; done
    time timeout 90 taskset -c 12 valgrind --tool=callgrind --callgrind-out-file="$dest.cg" \
      "$exe" --timings --flow "$src" "$dest.cg.pdf"
    cmp "$w/$task-before.pdf" "$dest.cg.pdf"
    callgrind_annotate --inclusive=yes --auto=no --threshold=100 "$dest.cg" > "$dest.cg-text"
  done
  python3 -B tools/census/yumark_graphics.py "$w/target-$version/release/examples/math_pdf"
done
python3 -B "$d/compare_families.py" "$w/before" "$w/after" "$w"
time timeout 160 taskset -c 8 python3 -B - "$w" > "$w/memory.jsonl" <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import sys

sys.path.insert(0, 'notes/verification/2026-12-27-rowan-comparison')
from compare import memory

os.environ.pop("MIMALLOC_ALLOW_THP", None)
with TemporaryDirectory() as tmp:
    for reverse in (False, True, False):
        versions = ("after", "before") if reverse else ("before", "after")
        for task in ("graphics", "paths", "edit"):
            for version in versions:
                memory(Path(sys.argv[1]), Path(tmp), task, version)
PY
for mode in default off; do
  time timeout 160 taskset -c 8 python3 -B "$n/compare.py" "$w" "$mode" > "$w/$mode.jsonl"
done
cd - > /dev/null
git diff --binary 6ff14303d6 7fd442b59c -- crates/yu-core/src | git -C "$w/after" apply -R
git worktree remove "$w/after"
git worktree remove "$w/before"
```
