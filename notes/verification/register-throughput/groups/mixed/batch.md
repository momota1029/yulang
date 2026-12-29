# 6 万行の売上集計で短い十進数を 4 個ずつ変換

[売上 6 万行](table.yu)で、Yulang 新旧だけを交互に動かした追加 63 周の実経過時間の中央値は、
**6.564 ms から 5.933 ms** に短縮した。新版が 6 ms を切ったのは 34 周。
最初の 5 処理系の比較では旧版 7.003 ms、新版 7.461 ms だった。
両方の比較で CPU 時間の中央値が短くなった。5 ms 台を安定して出せる段階には達していない。

## 5 処理系で 15 周

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) |
| --- | ---: | ---: |
| Yulang 変更前 | 7.003（4.951–11.810） | 6.907（4.955–11.400） |
| Yulang 変更後 | 7.461（5.471–11.148） | 6.591（5.478–10.207） |
| Rust | 10.367（9.027–13.831） | 10.210（8.988–12.432） |
| Polars | 17.034（14.765–32.749） | 16.575（14.566–18.707） |
| R data.table | 32（25–70） | 29（26–38） |

同じ周の実経過時間で新版が旧版より短かったのは 15 周中 7 周。中央値は旧版より 6.5% 長く、
CPU 時間の中央値は 4.6% 短かった。今回の Rust、Polars、R の実装より実経過時間が短かったのは
それぞれ 14 周、15 周、15 周だった。

[計測記録](batch.jsonl)から予熱各 1 回を除く 15 回の中央値（最小–最大）を示した。
ファイルを開いてから結果全体をメモリ上に整形するまでを測った。
起動、コンパイル、試行間の待機、検算は除いた。Yulang は新旧とも全試行で `script` を使った。
[Rust](resident.rs) は既知の 3 列を直接集計し、[Polars](polars.py) と [R data.table](groups.R) は列型を指定した。
全 80 試行の入力は[前回](scan.md)と同じ 1,361,078 バイト。
毎回、全出力が整数で独立に集計した 36,775 バイトの正解に一致した。

| 処理系 | ユーザー時間 (ms) | システム時間 (ms) | 軽微なページフォルト (回) | 非自発的な切り替え (回) |
| --- | ---: | ---: | ---: | ---: |
| Yulang 変更前 | 6.792（0.000–8.605） | 0.000（0.000–11.406） | 0（0–469） | 2（0–3） |
| Yulang 変更後 | 5.638（2.682–7.591） | 0.391（0.000–7.034） | 0（0–469） | 1（0–3） |
| Rust | 9.254（6.581–12.440） | 0.000（0.000–3.663） | 1（0–9） | 2（2–7） |

Linux の `getrusage` で計時区間を挟んだプロセス全体の差分。ユーザー時間とシステム時間は 1 µs 単位。
時計を読む時間も含むため、合計は表の CPU 時間とわずかに異なる場合がある。

## Yulang の新旧だけで追加 63 周

最初の比較で実経過時間と CPU 時間の中央値が逆方向に動いたため、
同じ CPU、同じファイル内容、同じ実行用プログラムで新旧を続けて動かした。
[追加の全試行](batch-paired.jsonl)も予熱各 1 回を除く中央値（最小–最大）を示す。
63 周とも周ごとに先に動かす版を交替した。予熱を含む 128 試行とも実行器は `script` で、全出力が一致した。

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) | 6 ms 未満の周数（実経過時間） |
| --- | ---: | ---: | ---: |
| Yulang 変更前 | 6.564（4.870–9.045） | 6.501（4.875–8.950） | 15 / 63 |
| Yulang 変更後 | 5.933（3.947–10.190） | 5.858（3.950–7.959） | 34 / 63 |

中央値の短縮率は実経過時間で 9.6%、CPU 時間で 9.9%。
同じ周で新版の方が短かったのは、実経過時間で 46 周、CPU 時間で 47 周だった。
新版の実経過時間の中央値は、新版を先に動かした 32 周で 5.796 ms、後に動かした 31 周で 5.944 ms。
最長では 10 ms を超えた。いずれの比較でも本測定中のメジャーページフォルトは新旧とも 0 回だった。
負荷や試行間隔が異なるため、2 回の比較の値は混ぜていない。割合は丸める前の値で計算した。

## メモリ確保

| Yulang | 確保 | 再確保 | 合計 | 要求バイト数 |
| --- | ---: | ---: | ---: | ---: |
| 変更前 | 5,216 | 33 | 5,249 | 4,710,511 |
| 変更後 | 3,215 | 34 | 3,249 | 4,632,781 |

確保と再確保の合計は 2,000 回（38.1%）減り、要求バイト数は 77,730 バイト（1.7%）減った。
[計数用プログラム](allocations.rs)を[別に実行](allocations.py)し、
[新旧各 1 回](batch-allocations.jsonl)の `run_with_args` が mimalloc に送った要求を数えた。
ゼロ初期化を伴う確保も含め、再確保は新しいサイズ全体を計上した。ピークメモリは測っていない。
新旧とも全出力を照合し、速度比較時にはこの計数を外した。

## CPU サンプル

[既存の手順](fill.md#再現方法)で `resident.rs` の `--check` を 64 回にして、
`perf record -e cpu-clock:u -F 3000` でプロセスの準備も含めて記録した。
[前回の変更後](scan.md#測定方法と再現)は 1,532 件中 306 件（20.0%）が
`numbers::required_list`、今回は 1,505 件中 199 件（13.2%）が `numbers::batch::convert` に帰属した。
次いでキーの番号付けが 191 件（12.7%）、表の判定が 103 件（6.8%）だった。
全 64 回で正解を照合し、記録の損失は 0 件。`/proc/schedstat` が読めないという警告があった。
負荷や関数のインライン化の違いがあるため、比率から各処理の短縮時間は求められない。

## 変更と適用範囲

[売上集計](table.yu)は[前回](scan.md)と同じ。毎回 [CSV ファイル](README.md#比較する仕事)を開き、
文字列キーで 60,000 行を分類し、初出順に 1,000 店舗の件数、数量、売上を求める。
今回の変更は 2 列、計 120,000 個の必須値の変換と、店ごとの文字列の組み立てに効く。
入力や集計結果を実行間で保存しない。

### 短い十進数

[必須列の読み取り](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/numbers.rs)では、
元の表を参照でき、4 要素以上あり、実行時に x86-64 の AVX2 が使える場合に限り、
[4 要素ずつの変換](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/numbers/batch.rs)を試す。

- 各セルが 1〜8 バイトで、原文の先頭からセル末尾まで 8 バイト以上あるときに、
  その末尾にそろえた 8 バイトを読む。前のセルや区切りと、先頭の符号 1 個だけを除外する。
- 各セルが ASCII 数字を 1 個以上含み、小数点が高々 1 個で、他の文字を含まないことを調べる。
  小数点を詰め、2 桁、4 桁、8 桁の順に整数を組み立てる。仮数は最大 99,999,999、
  分母は最大 10⁷ で、いずれも binary64 で正確に表せる。除算で 1 回だけ丸めて符号を付け、負のゼロを保つ。
  [Fresh.Number.binary64](../../../../../lean/Fresh/Number.lean) の符号と丸めに対応する。
- 4 要素のうち 1 個でも範囲外なら、その組の先頭から元の変換を行う。失敗が 2 組連続すると
  残りは 1 個ずつ処理する。末尾の 1〜3 個も元の処理で読む。欠損や不正な値があれば
  変換済みの列を破棄し、[標準ライブラリ](../../../../../lib/std/stats/table.yu)の診断順を保つ。
  指数表記などがまばらに入ると、同じ範囲を 2 度読む負担が残る。

### 出力の組み立て

[VM](../../../../../crates/yu-core/src/recursive/branch/vm.rs) の直接評価で使う
[文字列の作業領域](../../../../../crates/yu-core/src/recursive/branch/vm/text.rs)を 1 回の実行内で共有する。
表示順と連結順は [UnionFlow.showValue と binary](../../../../../lean/Fresh/UnionSafe.lean) に従う。
結果ごとに独立した文字列を返し、使用後に容量が 16 KiB を超える作業領域は手放す。
VM ごとに空の String が 1 個増え、小さい作業領域は実行が終わるまで保持することがある。

入力のバイト数、行数、出力量に対して、列数と式が固定で辞書操作が平均定数時間なら全体は引き続き線形。
4 要素ずつの変換で追加の列を作らない。核との対応は設計上の説明で、Rust 実装との等価性は未証明。
Lean の変更、実行、公理監査は行っていない。

## 測定方法と再現

2026-12-26、WSL2 Linux 6.18.58.1、Core i7-12700、論理 CPU 8。
rustc 1.100.1、Python 3.14.4、Polars 2.2.0、R 4.5.2、data.table 1.17.0。
Yulang は release、syntax と mimalloc が有効、JIT は無効。
[比較スクリプト](compare.py)がプロセスを 1 つずつ動かし、ライブラリの並列数を 1 に制限する。
予熱は表の順に各 1 回、本測定は 1 周ごとに逆順で回す。
[前々回の最初の 3 回](fill.md)で振れ幅が大きかったため、前回と同じく初めから 15 回に固定した。
共用マシンでの観測であり、起動込みの性能や他の入力に対する優劣はこの比較からは分からない。

時間とメモリ確保の比較は `54299b89bd` を基準に、下の記録の直前の 3 コミット分の差分で再現できる。
変更前には[前回の変更後](scan.md#測定方法と再現)と同じ release 成果物を使った。
変更後はそのビルド先を複製し、`cargo clean --release -p yu-core` 後にコアを再ビルドした。
並行して入った標準ライブラリなどの変更はこの速度比較に含めていない。

```sh
h=notes/verification/register-throughput/groups/mixed
work=$(mktemp -d)
git worktree add --detach "$work/before" 54299b89bd
git worktree add --detach "$work/after" 54299b89bd
record=$(git log -1 --format=%H --diff-filter=A -- "$h/batch.jsonl")
git diff "$record~4" "$record^" -- crates/yu-core/src "$h" | git -C "$work/after" apply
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
python -B "$h/allocations.py" "$before" "$after" --rows 60000 --seed 16002 > "$work/batch-allocations.jsonl"
python -B "$h/compare.py" "$before" "$after" --paired --samples 15 --cpu 8 --rows 60000 --seed 16002 > "$work/batch.jsonl"
python -B "$h/compare.py" "$before" "$after" --paired --yulang-only --samples 63 --cpu 8 --rows 60000 --seed 16002 > "$work/batch-paired.jsonl"
```

試作、CPU サンプル、確保の計数、言語間比較を分け、方向の異なる計測結果を確かめるため、
承認済みの拡大枠（20 起動、計 10 分以内）で **18 起動、合計約 97 秒** を使った。
予備比較 3 起動（約 2 秒）、CPU サンプル 3 起動（約 1 秒）、確保の調査 3 起動（約 38 秒）、
5 処理系の比較 6 起動（約 32 秒）、新旧の追加比較 3 起動（約 24 秒）。
実行を制御する親も計上し、事前のビルドと計時を伴わない動作検査は除いた。


### 実装選択時の予備比較

同じ CSV をあらかじめ読み、区切り位置を u32 で用意した。試作を単独の Rust プログラムに取り出し、
`rustc --edition=2024 -O` でビルドして `taskset -c 8` で実行した。
数値は実際の 2 列を変換し、出力をビット列で比較した。予熱 1 回、比較の順を交替した本測定 3 回の中央値（最小–最大）を示す。

- 最初の実経過時間は 2 列分で従来 1.939（1.721–9.881）ms、
  4 個ずつ 2.037（1.423–2.114）ms で判定を保留した。
- 2 回目は `CLOCK_PROCESS_CPUTIME_ID` で、各回に 8 回変換した平均を取った。
  2 列をビット列の配列へ移すところまで含め、従来 1.613（1.607–1.628）ms、
  4 個ずつ 1.371（1.266–1.462）ms、直近の値を 1,024 枠に保存する案 1.933（1.640–2.293）ms。
- 3 回目の同じ CPU 時間は従来 2.770（2.475–3.285）ms、
  4 個ずつ 1.859（1.839–2.115）ms、符号を先に 1 個ずつ処理する案 2.428（1.824–3.608）ms。
- 同じ 2 回目の表の走査は従来 0.524（0.479–0.584）ms、改行位置を別に調べる案 0.619（0.611–0.646）ms。
  キーの番号付けは従来 0.913（0.890–0.922）ms、短いキーを枠に埋め込む案 0.870（0.855–0.884）ms。
  3 回目のキーは従来 0.938（0.915–1.026）ms、埋め込む案 0.926（0.893–1.182）ms、
  ハッシュへの渡し方も変える案 3.117（2.871–3.222）ms。これらの表とキーの変更は見送った。

ここでの試作は列の処理を単独で比較するためのもの。最終版は連続失敗時の打ち切りを加えた。
試作間で負荷とコンパイル結果は異なり、個別の差分をそのまま合計することはできない。

## 正しさの検査

- 単体 109 件を通過し、既定で無効の計時用 1 件を除外した。
  4 要素の各位置で長さ 1〜8 の各バイトを 256 通りに変え、符号なし、負符号と小数点あり、正符号ありの
  3 系列、計 110,592 組で短い数値の判定と変換結果のビット列を従来版と照合した。
  連続した失敗、余り、負のゼロ、文字列の再利用後も以前の値が残ること、容量上限も検査した。
- [売上と混在列](verify.py)の 76 件、[整数列](../verify.py)の 49 件、
  [Python と型付きの表の照合](../../../../../tools/stats/check_dataframe.py)の 512 件を通過した。
  追加した 8 件では短い小数を 512 行読んだ後の余り 0〜3 個と、次の 4 個それぞれに
  不正値を置いたときの診断行を調べた。
- [固定入力と実行例](../../verify.py)は新旧で終了状態、標準出力、標準エラーが一致した。
  固定 610 件は型検査成功 317、診断あり 293。現行例 60 件は型検査と実行に成功した。
- 結合 7 ターゲットの 693 件、統計の関連 130 件、書式、依存関係、ワークスペース、
  既定機能なしのコア、Wasm のコンパイル検査を通過した。
  Rust のテスト、既定機能なしと Wasm の検査は `255aab04dd` に変更を載せた状態で、CLI の検査は速度比較と同じ組で行った。
  公開前の載せ直し後も書式、依存関係、ワークスペース検査を通過した。
  全テスト、JIT、AVX2 のない実機、Wasm の実行と速度は未検証。

```sh
export YULANG_CACHE=off
python3 -B "$h/verify.py" "$before" "$after"
python3 -B tools/stats/check_dataframe.py "$after"
python3 -B "$h/../verify.py" "$before" "$after"
python3 -B "$h/../../verify.py" "$before" "$after"
git worktree add --detach "$work/checked" 255aab04dd
git diff "$record~4" "$record^" -- crates/yu-core/src | git -C "$work/checked" apply
cd "$work/checked" || exit 1
export CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked -p yu-core --features syntax --lib -- \
  primitive::columns primitive::fields lists::fields lists::replace value::rows word_tests:: \
  vm::sum::fill host::text:: binary64_display branch::vm::tests:: lists::walk lists::equality --test-threads=2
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
