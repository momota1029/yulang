# 6 万行の売上集計でファイルの検査と小数の変換を短縮

[店舗別の売上集計](table.yu)で、5 処理系を交互に動かすと実経過時間の中央値が
**3.760 ms から 3.504 ms** に短縮した。Yulang の新旧だけを動かすと
**5.185 ms から 4.911 ms** だった。どちらでも短くなったが、中央値が 3 ms 台に入ったのは前者だけで、
変更前も同じく 3 ms 台だった。負荷や試行間隔が違うため、短縮率は各測定内の丸める前の値から計算した。

## 5 処理系で 15 周

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) |
| --- | ---: | ---: |
| Yulang 変更前 | 3.760（2.851–4.679） | 3.763（2.855–4.627） |
| Yulang 変更後 | 3.504（2.535–5.416） | 3.508（2.539–5.351） |
| Rust | 6.820（5.795–9.830） | 6.776（5.784–9.786） |
| Polars | 11.196（8.139–14.115） | 11.082（8.122–14.106） |
| R data.table | 20（15–24） | 19（15–24） |

実経過時間、CPU 時間ともに中央値が 6.8% 短くなり、新版の方が短かったのは 15 周中 10 周だった。
実経過時間が 4 ms 未満の周は 9 周から 10 周になった。最長の試行は新版の方が長かった。

今回の新版は 15 周すべてで、[Rust の実装](resident.rs)、[Polars](polars.py)、
[R data.table](groups.R) より実経過時間が短かった。
各中央値と比べた短縮率は順に 48.6%、68.7%、82.5%。

[全試行の記録](plain.jsonl)から予熱各 1 回を除く中央値（最小–最大）を示した。
毎回 [同じ CSV](README.md#比較する仕事) を開き、初出順に 1,000 店舗の件数、数量、売上を
すべてメモリ上で整形するまでを測定した。起動、コンパイル、試行間の待機、検算は計時外。
入力は 1,361,078 バイト。予熱を含む全 80 試行で、整数で独立に集計した 36,775 バイトの正解と一致した。
Yulang の実行器はすべて `script` だった。Rust は既知の 3 列を直接集計し、Polars と R は列型を指定した。
Yulang は文字列の表から必要な列を取り出す。この比較の範囲は各実装とこの入力に限る。

| 処理系 | ユーザー時間 (ms) | システム時間 (ms) | 軽微なページフォルト (回) | 非自発的な切り替え (回) |
| --- | ---: | ---: | ---: | ---: |
| Yulang 変更前 | 3.504（0.000–4.498） | 0.035（0.000–4.063） | 0（0–336） | 1（1–1） |
| Yulang 変更後 | 3.509（1.757–4.320） | 0.000（0.000–2.104） | 0（0–336） | 1（0–2） |
| Rust | 6.781（2.581–9.801） | 0.000（0.000–3.378） | 0（0–9） | 1（1–2） |

Linux の `getrusage` で計時区間を挟んだプロセス全体の差分。
ユーザー時間とシステム時間は 1 µs 単位で、時計を読む時間も含むため、合計が表の CPU 時間とわずかに異なる場合がある。

## Yulang の新旧だけで 63 周

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) | 4 ms 未満の周数（実経過時間） |
| --- | ---: | ---: | ---: |
| Yulang 変更前 | 5.185（3.839–8.154） | 5.176（3.844–8.057） | 1 / 63 |
| Yulang 変更後 | 4.911（3.381–6.805） | 4.897（3.386–6.771） | 2 / 63 |

実経過時間の中央値は 5.3%、CPU 時間の中央値は 5.4% 短くなった。
同じ周で新版の方が短かったのは実経過時間、CPU 時間ともに 63 周中 44 周だった。
新版の実経過時間の中央値は、新版を先に動かした 32 周で 4.816 ms、後に動かした 31 周で 4.941 ms だった。
[前回](keys.md)の新版だけを見れば 4.342 ms で今回より短い。
同じコードを測った今回の旧版との差が大きく、異なる回の記録から変更の効果を切り分けることは難しい。

[新旧だけの記録](plain-paired.jsonl)も予熱各 1 回を除く中央値（最小–最大）を示した。
実行器は全試行で `script`。予熱を含む全 128 試行で同じ正解に一致した。

## 確保量と CPU サンプル

| Yulang | 確保 | 再確保 | 合計 | 要求バイト数 |
| --- | ---: | ---: | ---: | ---: |
| 変更前 | 3,215 | 34 | 3,249 | 4,567,245 |
| 変更後 | 3,215 | 34 | 3,249 | 4,567,245 |

[別に計数した新旧各 1 回](plain-allocations.jsonl)では、
[計数用プログラム](allocations.rs)がコンパイル後の `run_with_args` で mimalloc に渡る要求を記録した。
ゼロ初期化を伴う確保も数え、再確保は新しいサイズ全体を計上した。ピークメモリは測っていない。
今回の確保回数、再確保回数、要求バイト数は新旧で同じだった。時間の比較では計数を外した。
CLI のファイルサイズは 31,041,408 バイトから 31,070,144 バイトに増えた。

[前回](keys.md#確保量と-cpu-サンプル)と同じく、[resident.rs](resident.rs) の `--check` を 64 回にして全出力を照合し、
`perf record -e cpu-clock:u -F 3000` でプロセスの準備も含めて記録した。
損失は 0 件で、`/proc/schedstat` が読めないという警告があった。

| 帰属先 | 前回の変更後（1,213 件中） | 今回の変更後（1,244 件中） |
| --- | ---: | ---: |
| 数値変換 `batch::convert` | 186（15.3%） | 167（13.4%） |
| 表の判定 `rectangle` | 98（8.1%） | 122（9.8%） |
| キーの番号付け `direct::encode` | 80（6.6%） | 87（7.0%） |
| `core::str::converts::from_utf8` | 33（2.7%） | 2（0.2%） |
| `memchr_aligned` | 26（2.1%） | 1（0.1%） |

変更後は引用符を探すループが表の判定に含まれる。関数ごとの比率は、インライン化やマシンの負荷、
標本のばらつきに左右される。この表から処理別の短縮時間は算出できない。

## 読み取りと数値変換

[ファイルの読み取り](../../../../../crates/yu-core/src/effect/nominal/syntax/script/host/text.rs)では、
64 KiB〜16 MiB の通常ファイルが事前に得たバイト数でちょうど終わるときに、
4 KiB ごとに ASCII だけのブロックを飛ばす。ASCII の直後は必ず文字境界になる。
非 ASCII を含む最初のブロックの先頭から末尾までを標準の UTF-8 検査に渡す。
最後に端数だけ残った場合も検査する。ファイルの長さが変わった場合や不正な入力は、
従来どおり [read_text](../../../../../lib/std/io/file.yu) の読み取り結果とエラーを返す経路に戻る。

[表の判定](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/rectangle.rs)では、
区切り位置を確保する前に ASCII の二重引用符を検索する。128 バイト分の比較結果をまとめ、端数も検査する。
UTF-8 の複数バイト文字にこのバイトは現れない。引用符がなければ従来と同じ規則で区切る。
[列の取り出し](../../../../../crates/yu-core/src/recursive/branch/vm/lists/fields.rs)では、
共有した区切り位置から隣接する 2 個を一緒に取り出す。最初と最後の組が範囲内にあることは列ごとに検査済み。
[FieldBoundary](../../../../../lean/Yulang/FieldBoundary.lean) の境界の条件と
[NestedColumns](../../../../../lean/Yulang/NestedColumns.lean) の列の順序は変わらない。

[必須の数値列](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/numbers/batch.rs)の
x86-64 AVX2 経路で、4 件ずつ次の操作を行う。

1. 各欄の終端までの 8 バイトを範囲検査付きで読む。
   バイト数から 1 を引いた 64 ビットの値が 0〜7 に収まるか、4 件をまとめて判定する。
   長さ 0 では最大値に折り返す。隣の欄のバイトと先頭の符号は数字の検査から外す。
2. 小数点ごとに「8 と右側のバイト数の和」を足す。小数点なしなら 0、1 個なら 8〜15、
   2 個以上なら 17 以上になる。点が 1 個以下なら、下位 3 ビットが小数部の桁数を表す。
   除外したビット数とこの和を足すと、符号だけ、または符号を除いて点だけなら 64 になる。
   数字が 1 個以上あって点が 1 個以下なら、この値は 64 未満になる。
3. 小数部が 0〜7 桁のとき、除数は 10 の 0〜7 乗で、5 の 7 乗は 17 ビットに収まる。
   binary64 表現の下位 32 ビットがすべて 0 なので、上位 32 ビットだけを一度の並べ替えで選べる。
   整数と除数を正確に表し、除算で 1 回だけ丸め、最後に符号を取り付ける。
   [parse_number](../../../../../lib/std/stats/table.yu) と同じく負のゼロを保つ。

新旧の release 版 CLI を `nm -CS` と `objdump -d` で確認した。
共有した区切り位置を使う `batch::convert` の一括変換部分では、
小数点の集計の `vpsadbw` と整数を binary64 に変換する `vcvtdq2pd` がそれぞれ 2 命令から 1 命令になった。
`vpermd` と除算の `vdivpd` はどちらの版も各 1 命令だった。

1 件でも判定が外れた組は先頭から通常の変換を使う。欠測や変換失敗の順序も変えない。
[Fresh.Number.binary64](../../../../../lean/Fresh/Number.lean) との対応は設計上の説明で、
Rust との等価性は未証明。Lean の変更、実行、公理監査は行っていない。

各処理は定数個の値だけを追加で保持する。列数と集計式を固定し辞書操作を平均定数時間とすると、
時間は引き続き入力バイト数、行数、出力量の和に比例する。非 ASCII や引用符が序盤にある入力では
ブロックの残りにも比較が走る。長い数値が続く場合は、従来と同じく 2 組連続で外れた時点で一括変換を打ち切る。

## 個別の処理での予備比較

同じ CSV を使い、作業用の Rust プログラムで候補を絞った。
`rustc --edition=2024 -O` でビルドして `taskset -c 8` で実行した。
各候補で予熱 1 周と本測定 3 周を行い、周ごとに実行順を反転した。
1 周あたり 8 回のプロセス CPU 時間の平均を取り、中央値（最小–最大）を ms で示す。
計時の外で、従来版と値や判定が一致することを確かめた。

| 検査または処理 | 変更前 | 採用した方式 |
| --- | ---: | ---: |
| UTF-8、元の ASCII ファイル | 0.051（0.050–0.056） | 0.035（0.032–0.036） |
| UTF-8、末尾 3 バイトを「猫」に置換 | 0.062（0.048–0.062） | 0.041（0.039–0.044） |
| UTF-8、先頭と末尾 3 バイトを「猫」に置換 | 0.059（0.049–0.061） | 0.062（0.046–0.070） |
| 引用符の検索 | 0.129（0.123–0.131） | 0.049（0.038–0.050） |
| 引用符の検索から区切り位置の作成まで | 0.892（0.771–1.033） | 0.631（0.592–0.739） |
| 2 列の数値変換 | 1.003（0.824–1.148） | 0.679（0.668–1.177） |

引用符と数値変換の最終比較は mimalloc を使用した。数値変換ではあらかじめ用意した
u32 の区切り位置から 3 セルおきに範囲を作り、単価と数量を 6 万個ずつ `Vec<f64>` に出力した。
変換前のフィールドを Rust で個別に読み直した値とも全ビットを比較した。
区切り位置を 4 個ずつ書き出す別の試作は、引用符検査を除いた比較で 0.528（0.517–0.537）から
0.622（0.481–0.686）になり採用しなかった。個別の比較はビルド中に行い、特に数値変換で範囲が重なる。
これらの差を足して集計全体の短縮時間を推定することはできない。

## 測定方法と再現

2026-12-26、WSL2 Linux 6.18.58.1、Core i7-12700、論理 CPU 8。
rustc 1.100.1、Python 3.14.4、Polars 2.2.0、R 4.5.2、data.table 1.17.0。
Yulang は release、syntax と mimalloc が有効、JIT は無効。
[比較スクリプト](compare.py)がプロセスを 1 つずつ動かし、ライブラリの並列数を 1 に制限する。
予熱は表の順に各 1 回、本測定は 1 周ごとに逆順で回す。
[以前](batch.md)に 5 処理系の比較と新旧だけの比較で傾向が分かれたため、今回は初めから両方を採用した。
共用マシンでの観測であり、起動込みの性能や他の入力に対する優劣はこの比較からは分からない。

時間とメモリ確保の比較は `550f8261eb` を基準に、この記録の直前の 3 コミット分の差分で再現できる。
実測では新旧とも既存の release ビルド先を別々に複製し、
`cargo clean --release -p yu-core` 後にそれぞれのコアを再ビルドした。

```sh
h=notes/verification/register-throughput/groups/mixed
work=$(mktemp -d)
git worktree add --detach "$work/before" 550f8261eb
git worktree add --detach "$work/after" 550f8261eb
record=$(git log -1 --format=%H --diff-filter=A -- "$h/plain.jsonl")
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
python -B "$h/allocations.py" "$before" "$after" --rows 60000 --seed 16002 > "$work/plain-allocations.jsonl"
python -B "$h/compare.py" "$before" "$after" --paired --samples 15 --cpu 8 --rows 60000 --seed 16002 > "$work/plain.jsonl"
python -B "$h/compare.py" "$before" "$after" --paired --yulang-only --samples 63 --cpu 8 --rows 60000 --seed 16002 > "$work/plain-paired.jsonl"
```

予備比較で 5 起動（約 2 秒）、確保の計数で 3 起動（約 24 秒）、
CPU サンプルで 3 起動（約 1 秒）、5 処理系で 6 起動（約 21 秒）、
新旧のみで 3 起動（約 16 秒）、計 **20 起動、約 64 秒** を使った。
許可を得て拡大した範囲のうち、今回の計画は 20 起動、10 分以内。
秒数は各計測コマンドの経過時間を秒単位で記録した概算で、コアのビルドと正しさの検査を除く。
ビルド中にメモリが逼迫して結合試験の親シェルが終了したが、試験本体は 11 対象とも完了を確認した。
処理系間の時間比較はビルドと検査をすべて終えた後に実施した。

## 正しさの検査

- 単体テスト 116 件が通過し、既定で無効の計時用 1 件を除外した。
  8 バイト中の小数点の配置全 256 通り、空欄、9 バイト、負のゼロ、4 件の各位置での 1 バイト置換を検査した。
  引用符は 128 バイトの前後と端数部分、ファイルは不正な UTF-8、読み取り途中の長さの変化と割り込みを含む。
- 作業用の Rust プログラムでも新旧の一括変換と従来の 1 件ずつの変換を照合した。
  4 件を 1 組として符号、長さ、数字、小数点、任意のバイトを変えた 50 万組で、成功 213,817 組の全ビットと
  一括変換できなかった 286,183 組の判定が一致した。UTF-8 の成否と、有効な文字列での引用符検出を
  ブロック境界などで 1 バイトずつ置換した 39,936 件について標準処理と照合した。
- [売上と混在列](verify.py)の 77 件、[整数列](../verify.py)の 49 件、
  [Python と型付きの表の照合](../../../../../tools/stats/check_dataframe.py)の 722 件を通過した。
- [固定入力と実行例](../../verify.py)は新旧で終了状態、標準出力、標準エラーが一致した。
  固定 610 件は型検査成功 317、診断あり 293。現行例 60 件は型検査と実行に成功した。
- 結合 11 ターゲットの 768 件、統計の関連 13 件、書式、依存関係、ワークスペース、
  既定機能なしのコア、Wasm のコンパイル検査を通過した。
  全テスト、JIT、AVX2 のない実機、Wasm の実行と速度は未検証。

```sh
export YULANG_CACHE=off
python3 -B "$h/verify.py" "$before" "$after"
python3 -B tools/stats/check_dataframe.py "$after"
python3 -B "$h/../verify.py" "$before" "$after"
python3 -B "$h/../../verify.py" "$before" "$after"
export CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked -p yu-core --features syntax --lib -- \
  primitive::columns primitive::fields lists::fields lists::replace value::rows word_tests:: \
  vm::sum::fill host::text:: binary64_display branch::vm::tests:: lists::walk lists::equality --test-threads=2
cargo test --locked -p yu-core --features syntax --test cps_runtime --test cli_cps \
  --test script_nested_columns --test script_text --test script_arrays --test script_list_view \
  --test script_lists --test script_file --test script_file_at --test script_file_chunks \
  --test script_ambient --no-fail-fast -- --test-threads=2
cargo test --locked -p yu-core --features syntax --test script_stats -- \
  missing_columns streaming_groups csv_ repeated_row_indices factor numeric_tables table_and_mask_shape group_indices --test-threads=1
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
cargo check --locked -p yu-core --no-default-features
cargo check --locked -p yu-playground --target wasm32-unknown-unknown
```
