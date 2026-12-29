# 6 万行の売上集計で配列の初期化とメモリ確保を削減

初回 3 回と追加 15 回を合わせた実経過時間の中央値は、Yulang が **13.744 ms から 9.617 ms** に短縮した。
同じ 18 回で Rust は 11.052 ms、Polars は 22.887 ms、R data.table は 31.5 ms。
変更後は 18 回中 10 回で 10 ms を切った。両組とも最初の本測定が特に遅く、安定して 10 ms を切るには至っていない。

## [追加の 15 回](fill-extra.jsonl)

変更後の実経過時間の中央値は変更前より 27.1%、Rust より 14.8% 短かった。
同じ周で変更前より短かったのは 12 回、Rust より短かったのは 11 回。10 ms 未満は 9 回だった。

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) |
| --- | ---: | ---: |
| Yulang 変更前 | 13.023（10.337–26.029） | 12.153（10.312–26.005） |
| Yulang 変更後 | 9.490（7.787–136.700） | 9.194（7.777–109.742） |
| Rust | 11.135（9.121–16.454） | 10.515（9.038–12.813） |
| Polars | 24.666（14.460–43.664） | 16.736（14.363–25.850） |
| R data.table | 32（24–73） | 28（24–35） |

## [初回の 3 回](fill.jsonl)

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) |
| --- | ---: | ---: |
| Yulang 変更前 | 19.964（12.200–30.574） | 13.496（10.458–27.730） |
| Yulang 変更後 | 13.282（7.781–49.651） | 7.792（7.760–43.293） |
| Rust | 10.038（9.233–11.228） | 9.706（8.800–10.013） |
| Polars | 20.962（19.081–32.265） | 18.920（16.825–20.890） |
| R data.table | 31（26–49） | 28（25–30） |

初回は変更後の実経過時間の中央値が Rust より長く、CPU 時間の中央値は短かった。
共用マシンでの試行間の差が大きく、2 組のいずれも最初の本測定で Yulang 変更後が最長となった。
追加測定の最長 136.700 ms では CPU 時間も 109.742 ms に達しており、待ち時間だけでは説明できない。
このばらつきの原因は未特定で、処理系の優劣を一般化できない。すべての本測定を集計に含めた。

各表はそれぞれ予熱 1 回を除く中央値（最小–最大）。割合は丸める前の値から求めた。
毎回ファイルを開いてから、初出順の 1,000 店舗の件数・数量・売上をメモリに整形するまでを測った。
起動、コンパイル、出力の検算は含まない。Yulang は新旧とも全試行で `script` を選択した。
[前回](compact.md)と同じ [Yulang プログラム](table.yu)、CSV 1,361,078 バイト、期待出力 36,775 バイトを使用。
予熱を含む 100 試行すべてで、独立した整数計算による正解と全バイトが一致した。

[入力と各処理系の実装](README.md#比較する仕事)は共通の正常な CSV を対象とする。
Yulang は表を作ってから必要な列を取得する。[Rust](resident.rs) は既知の 3 列を直接集計し、
[Polars](polars.py) と [R data.table](groups.R) は列の型を指定する。
別のデータやサイズ、起動を含む処理、ほかのマシンでの速さはこの測定からは分からない。

## メモリ確保

[確保の記録](allocations.jsonl)では、確保と再確保を合わせた回数が **58.5%**、要求バイト数が **10.2%** 減った。

| Yulang | 確保 | 再確保 | 合計 | 要求バイト数 |
| --- | ---: | ---: | ---: | ---: |
| 変更前 | 12,570 | 99 | 12,669 | 7,629,831 |
| 変更後 | 5,223 | 32 | 5,255 | 6,851,665 |

[計数用プログラム](allocations.rs)を[別に実行](allocations.py)し、コンパイル後の
`run_with_args` 1 回だけを各版で調べた。mimalloc に転送するリクエストを数え、
ゼロ初期化を確保に含め、再確保ごとに新しいサイズ全体を足した。
この合計はピーク時のメモリ使用量を示さない。計数中の出力も全バイトを照合した。
速度比較では計数しない。

## 実行器で変えたところ

- [範囲の map](../../../../../crates/yu-core/src/recursive/branch/vm/sum/fill.rs)で
  同じ数値を繰り返す場合、列ごとに領域を一度予約して埋める。今回の 3 列では各反復の
  1 要素リストの生成、連結、束縛を省き、最後の一時値を残す。認識するのは、検査済みの命令が
  数値リテラルと列の作成・更新に限られ、読み書きの独立性と型を確認できる場合だけ。
  先頭の評価が済んでいる場合は、既存の 1 要素をそのまま使う。
  空の範囲、単一要素、ハンドラ付きの本体、64 ビット符号付き整数に収まらない定数などは
  元の命令で処理する。先行予約する要素は全列合計で最大 2²³ 個（64 MiB）。
  列数を c、長さを n とすると、出力の構築は O(cn)、列の予約回数は O(c) になる。
  [仕様 §3c.1](../../../../../spec/03c-control.md)、
  [map_trace](../../../../../lean/Yulang/CompoundAndMap.lean)、
  [pack_fold](../../../../../lean/Yulang/FoldColumns.lean)、
  [fill_eq](../../../../../lean/Yulang/OrderedLoops.lean) が順序と列の内容に対応する。
- [添字ごとの加算](../../../../../crates/yu-core/src/recursive/branch/vm/sum/scatter.rs)は
  独立した更新先ごとに式と型を選んで全行を走査する。キーの列は更新先の数だけ読み直す。
  更新回数は同じで、各列内の反復ごとの式と型の判定を減らす。
  各キーで元の行順を保ち、掛け算と足し算は個別に丸める。
  途中で失敗した場合は作業用の列をすべて破棄し、元の VM が処理する。
  [pair_eq と resume_eq](../../../../../lean/Yulang/FilteredColumns.lean) のように、最後の行は元のループに残す。
- [範囲の終了判定](../../../../../crates/yu-core/src/recursive/branch/vm.rs)では
  整数の `i > end - 1` を `i >= end` として直接比較し、任意精度整数の一時値を省く。
  [レジスタの代入](../../../../../crates/yu-core/src/recursive/branch/vm/choices.rs)で
  巻き戻しのための保存処理を先に行い、タグのない整数を複製するときに宛先の領域を再利用する。
- [文字列の連結](../../../../../crates/yu-core/src/recursive/branch/vm/text.rs)では
  i64 に収まる整数を直接書く。[浮動小数点数の表示](../../../../../crates/yu-core/src/recursive/branch/numbers.rs)は
  [Number.showFloat](../../../../../lean/Fresh/Number.lean) と同じく正確な十進展開を出す。
  絶対値が 2⁶⁴ 未満、既約分母が 2ᵏ（0 ≤ k ≤ 19）のときは整数部と余りを分ける。
  小数部は余りの 5ᵏ 倍を k 桁で書けばよい。この積は 10¹⁹ 未満なので u64 に収まる。
  整数値は小数部の 0 を 1 桁残す。正負のゼロ、非有限値、範囲外は従来の表示を使う。

核との対応は処理の説明に限られる。命令列を判定する Rust の実装、レジスタの保存と復元、
表示手順の等価性は未証明。Lean の変更、実行、公理監査は行っていない。

## 再現方法

2026-12-26、WSL2 Linux 6.18.58.1、Core i7-12700。rustc 1.100.1、Python 3.14.4、
Polars 2.2.0、R 4.5.2、data.table 1.17.0。Yulang は release、syntax と mimalloc が有効で JIT は無効。
[比較スクリプト](compare.py)は論理 CPU 8 に固定し、ライブラリの並列数を 1 に制限する。
予熱は変更前、変更後、Rust、Polars、R の順で、本測定を含め 1 周ごとに順序を反転した。
各処理系を起動したまま、標準入力で 1 回ずつ実行を指示する。指示を待つ時間は含めない。
通常の連続実行も引き続き選べる。

比較元は `2409181530`。計測用のコードを含む 7 コミット分の差分を同じ比較元に適用する。
実測では変更前のビルドから依存物を複製し、`cargo clean --release -p yu-core` でコアを再ビルドした。

```sh
h=notes/verification/register-throughput/groups/mixed
work=$(mktemp -d)
git worktree add --detach "$work/before" 2409181530
git worktree add --detach "$work/after" 2409181530
record=$(git log -1 --format=%H --diff-filter=A -- "$h/fill.jsonl")
git diff "$record~8" "$record^" -- crates/yu-core/src "$h" | git -C "$work/after" apply
for stage in before after; do
  (
    cd "$work/$stage" || exit 1
    export CARGO_TARGET_DIR="$work/target-$stage" CARGO_BUILD_JOBS=2
    cargo build --release --locked -p yu-core --features syntax --lib --bin yulang
    cargo build --release --locked -p yu-syntax --lib
  )
done
before="$work/target-before/release/yulang"
after="$work/target-after/release/yulang"
cd "$work/after" || exit 1
python -B "$h/allocations.py" "$before" "$after" --rows 60000 --seed 16002 > "$work/allocations.jsonl"
python -B "$h/compare.py" "$before" "$after" --paired --cpu 8 --rows 60000 --seed 16002 > "$work/fill.jsonl"
python -B "$h/compare.py" "$before" "$after" --paired --samples 15 --cpu 8 --rows 60000 --seed 16002 > "$work/fill-extra.jsonl"
```

変更前の調査では [前回の CPU サンプル](compact.md#cpu-サンプル)と同様に、
変更前の `resident.rs` で `--check` の実行回数だけを 64 回に変え、全出力を毎回照合した。
`perf record -e cpu-clock:u -F 3000` でプロセスの準備を含めて 2,362 サンプルを取得。
数値列の取得に 439 件、ASCII の走査に 203 件、キーの番号付けに 180 件、
添字ごとの加算に 136 件、十進表示の `dragon::format_exact` に 75 件が帰属した。
損失は 0 件で、`/proc/schedstat` を読めない警告があった。個別の変更の効果を測った値ではない。

短い処理の内訳と確保回数を分けて調べるため、承認済みの拡大枠で
CPU サンプルに 3 起動（約 2 秒）、確保回数の調査に親と子で 3 起動（約 33 秒）、
初回の比較に親と子で 6 起動（約 31 秒）を使った。
初回で所要時間の振れが大きく、実経過時間と CPU 時間で Rust との順位が逆転したため、
追加の比較を 1 組に限定し、各処理系の本測定を 15 回と決めてから実行した。
試行回数を起動後に親から渡す変更だけを加え、同じビルドのまま 6 起動（約 40 秒）を追加した。
計 18 起動、約 106 秒。事前のビルドと計時を伴わない検査は除く。

## 正しさの検査

- 同じ検査済みプログラムで高速化の有無を比較し、実行回数も確認した。
  [範囲と列](../../../../../crates/yu-core/src/effect/nominal/syntax/script/word_tests/fill.rs)は空と 1 要素、
  開始位置、変更前のリストを参照する変数、効果や桁数の大きい整数を含む。
  [既存の丸め検査](../../../../../crates/yu-core/src/effect/nominal/syntax/script/word_tests/scatter.rs)は、
  初期化も対象になったため、集計と初期化が各 1 回実行されたことを個別に検査する。
  積と和の丸めに関する期待出力はそのまま使った。さらに、2 列目の乗算で i64 の範囲を超えた場合に
  1 列目が二重に加算されないことを検査した。
- 単体 95 件が通過し、既定で無効の計時用 1 件は除外。計算済みの負のゼロ、確保量の上限、
  任意精度整数の復元、小数の 19 桁と 20 桁の境界を含む。結合 7 ターゲットの 693 件、統計の関連 110 件が通過した。
- [売上と混在列](verify.py)の 62 件、[整数列](../verify.py)の 49 件、型付きの表と Python の照合 512 件が通過した。
  [固定入力と実行例](../../verify.py)は新旧で終了状態、標準出力、標準エラーが一致した。
  固定 610 件は型検査成功 317、診断あり 293。現行例 60 件は型検査と実行に成功した。
- 書式、依存関係、ワークスペース、既定機能なしのコア、Wasm のコンパイル検査が通過した。
  全テスト、JIT、Wasm の実行と速度は未検証。

```sh
export YULANG_CACHE=off
python3 -B "$h/verify.py" "$before" "$after"
python3 -B tools/stats/check_dataframe.py "$after"
python3 -B "$h/../verify.py" "$before" "$after"
python3 -B "$h/../../verify.py" "$before" "$after"
export CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked -p yu-core --features syntax --lib -- \
  primitive::columns primitive::fields lists::fields lists::replace value::rows word_tests:: \
  vm::sum::fill binary64_display branch::vm::tests:: lists::walk lists::equality --test-threads=2
cargo test --locked -p yu-core --features syntax --test cps_runtime --test cli_cps \
  --test script_nested_columns --test script_text --test script_arrays --test script_list_view \
  --test script_lists --no-fail-fast -- --test-threads=2
cargo test --locked -p yu-core --features syntax --test script_stats -- \
  missing_columns streaming_groups csv_ repeated_row_indices factor bioc_storage:: dataframe:: \
  table group rejects_invalid_inputs_before_recycling_or_dropping_observations --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
cargo check --locked -p yu-core --no-default-features
cargo check --locked -p yu-playground --target wasm32-unknown-unknown
```
