# 6 万行の売上集計で店舗名の番号付けを短縮

[売上 6 万行の集計](table.yu)で、実経過時間の中央値が 2 通りの比較で 4 ms 台に入った。
5 処理系で 15 周したときは **5.303 ms から 4.886 ms**、
Yulang の新旧だけで 63 周したときは **5.196 ms から 4.342 ms** に短縮した。
[前回](batch.md)よりも旧版の時間が短い。以下の短縮率は今回の同じ比較内の丸める前の値から計算した。

## 5 処理系で 15 周

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) |
| --- | ---: | ---: |
| Yulang 変更前 | 5.303（3.399–6.027） | 5.286（3.389–6.009） |
| Yulang 変更後 | 4.886（3.075–6.726） | 4.776（3.077–6.681） |
| Rust | 8.513（6.181–11.505） | 8.391（6.122–11.328） |
| Polars | 13.369（11.823–15.309） | 13.312（11.803–15.186） |
| R data.table | 22（20–26） | 22（20–25） |

実経過時間の中央値が 7.9%、CPU 時間の中央値が 9.6% 短くなった。
同じ周で変更後の方が短かったのは実経過時間、CPU 時間ともに 15 周中 10 周。
5 ms 未満の周は 4 周から 10 周に増えた。最長の試行は変更後の方が長かった。

今回の変更後は全 15 周で、[Rust の実装](resident.rs)、[Polars](polars.py)、
[R data.table](groups.R) より実経過時間が短かった。
各中央値と比べた短縮率は順に 42.6%、63.4%、77.8%。
Rust は既知の 3 列を直接集計し、Polars と R は列型を指定した。
Yulang は文字列の表から必要な列を取り出す。ここでの結果は各実装とこの入力に限る。

[全試行の記録](keys.jsonl)から予熱各 1 回を除く中央値（最小–最大）を示した。
毎回 [同じ CSV](README.md#比較する仕事) を開いてから、初出順に並んだ 1,000 店舗の件数、数量、売上を
すべてメモリ上で整形するまでを測った。起動、コンパイル、試行間の待機、検算は計時外。
入力は 1,361,078 バイト。出力は予熱を含む全 80 試行で、整数を使って独立に集計した 36,775 バイトの正解と一致した。
Yulang の実行器はすべて `script` だった。

| 処理系 | ユーザー時間 (ms) | システム時間 (ms) | 軽微なページフォルト (回) | 非自発的な切り替え (回) |
| --- | ---: | ---: | ---: | ---: |
| Yulang 変更前 | 4.937（0.296–6.015） | 0.216（0.000–3.597） | 0（0–178） | 1（1–2） |
| Yulang 変更後 | 4.553（0.279–6.685） | 0.170（0.000–3.744） | 0（0–178） | 1（1–1） |
| Rust | 8.397（6.108–11.335） | 0.000（0.000–0.155） | 0（0–5） | 2（1–3） |

Linux の `getrusage` で計時区間を挟んだプロセス全体の差分。ユーザー時間とシステム時間は 1 µs 単位で、
時計を読む時間も含むため、合計が表の CPU 時間とわずかに異なる場合がある。

## Yulang の新旧だけで 63 周

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) | 5 ms 未満の周数（実経過時間） |
| --- | ---: | ---: | ---: |
| Yulang 変更前 | 5.196（3.268–6.450） | 5.131（3.271–6.454） | 25 / 63 |
| Yulang 変更後 | 4.342（2.626–6.071） | 4.346（2.629–6.076） | 59 / 63 |

実経過時間の中央値が 16.4%、CPU 時間の中央値が 15.3% 短くなった。
同じ周で変更後の方が短かったのは実経過時間、CPU 時間ともに 63 周中 55 周。
新版の実経過時間の中央値は、新版を先に動かした 32 周で 4.327 ms、後に動かした 31 周で 4.385 ms だった。
[新旧だけの記録](keys-paired.jsonl)も予熱各 1 回を除く中央値（最小–最大）を示した。
実行器は全試行で `script`。予熱を含む全 128 試行で同じ正解に一致した。
比較ごとに負荷と試行間隔が異なるので、15 周の記録とは別に集計した。

## 確保量と CPU サンプル

| Yulang | 確保 | 再確保 | 合計 | 要求バイト数 |
| --- | ---: | ---: | ---: | ---: |
| 変更前 | 3,215 | 34 | 3,249 | 4,632,781 |
| 変更後 | 3,215 | 34 | 3,249 | 4,567,245 |

[別に計数した新旧各 1 回](keys-allocations.jsonl)では、
[計数用プログラム](allocations.rs)がコンパイル後の `run_with_args` で mimalloc に渡る要求を記録した。
ゼロ初期化を伴う確保も数え、再確保は新しいサイズ全体を計上した。
番号付けに使う表の差と同じ 65,536 バイト減少し、確保回数は変わらなかった。ピークメモリは測っていない。
速度の比較では計数を外した。新旧の CLI のファイルサイズは 31,004,664 バイトと 31,011,128 バイトだった。

[前回](batch.md#cpu-サンプル)と同じく、`resident.rs` の `--check` を 64 回にして全出力を照合し、
`perf record -e cpu-clock:u -F 3000` でプロセスの準備も含めて記録した。
[前回の変更後](batch.md)は 1,505 件中 191 件（12.7%）が `levels::from_fields` に、
今回は 1,213 件中 80 件（6.6%）が `levels::direct::encode` に帰属した。
今回は数値変換が 186 件（15.3%）、表の判定が 98 件（8.1%）だった。
損失 0 件で、`/proc/schedstat` が読めないという警告があった。
異なる回の観測であり、負荷やコンパイラのインライン化が異なるため、比率から短縮時間は算出できない。

## キーへの番号付け

[標準ライブラリの factor](../../../../../lib/std/stats/group.yu) は、同じ文字列に同じ番号を付け、
最初に現れた順に名前を並べる。この順序は [BiocFiles.encodeNames と level_codes](../../../../../lean/Yulang/BiocFiles.lean) に従う。
文字の正規化や数字の読み替えはしない。

[区切り位置を共有する表](../../../../../crates/yu-core/src/recursive/branch/vm/lists/fields.rs)では、
列の先頭と末尾を一度確かめ、その範囲内で隣り合う 2 個の位置からフィールドを読む。
この表ではキー列と[必須の数値列](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/numbers.rs)の
各要素で位置情報の格納形式を分岐する必要がなくなった。
列の位置と順序は [NestedColumns](../../../../../lean/Yulang/NestedColumns.lean) に対応する。
数値の変換、演算順、出力処理は前回と同じ。格納形式別にコードが生成される分、実行ファイルが大きくなる可能性がある。

[新しい番号付け](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/levels/direct.rs)は
この形式で 12,288 要素以上の列に限る。初めの 32 個と、その直後から等間隔に拾った 32 個を調べる。
選んだ文字列が 1〜16 バイトの同じ長さで、末尾 8 バイトより前の部分が同じなら次の判定に進む。
短い文字列は 8 バイトまでゼロで埋め、長さは別に照合する。

1. 最初の文字列と異なるビットの位置を全サンプルから集める。
2. 各位置を 12 で割った余りに写す。写した後のビット数が変わらないときに限り、
   変わりうるビットのどの組み合わせも区別できる。
   この判定が失敗する列や条件外の列は[従来の番号付け](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/levels.rs)で処理する。
3. 判定に通った列でも、**全要素**で長さ、先頭部分、固定ビットを検査する。
   合えば相違ビットを同じ方法で 12 ビットに写し、4,096 枠から直接番号を引く。
   合わない名前は通常の辞書に入れる。判定条件が固定なので同じ名前は常に同じ側に入り、
   どちらでも初めて現れたときだけ共通の名前リストに追加する。

追加の事前読み取りは最大 64 件で、固定長の表は 32 KiB。
直接引ける場合は従来の 96 KiB の探索用の表を確保しない。
一方、抽出した文字列の偏りが強いと、多くの行で条件判定後に通常の辞書を引くため、遅くなりうる。
入力と出力を実行間で保持しない。列数と集計式を固定し辞書操作を平均定数時間とすると、
処理時間は従来どおり入力バイト数、行数、出力量の和に比例する。
核との対応は設計上の説明で、Rust との等価性は未証明。Lean の変更、実行、公理監査は行っていない。

## 番号付けだけの予備比較

最終候補について、同じ CSV の区切り位置を u32 で用意し、6 万個のキーを処理した。
[従来の encode_items](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/levels.rs) と
[新しい処理](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/levels/direct.rs)を
単独の Rust プログラムに取り出した。VM のリストの代わりに 3 セルごとに範囲を作るイテレータを渡し、
最初の名前を `Arc<str>` で保持し、名前と i64 の番号を配列で返した。
`rustc --edition=2024 -O` でビルドし、`taskset -c 8` で実行した。
毎回、全件の名前と番号を計時後に比較した。予熱 1 周、本測定 3 周で、新旧の順を交替した。
各周に 8 回ずつ実行したプロセス CPU 時間の平均を取り、その中央値（最小–最大）を ms で示す。

| キーの分布 | 変更前 | 変更後 |
| --- | ---: | ---: |
| 元の店舗名 | 1.130（1.074–1.365） | 0.648（0.631–1.023） |
| 末尾 4 バイトだけを使用 | 1.352（1.351–1.380） | 0.938（0.919–0.944） |
| 937 行ごとに同じ名前 | 1.001（0.961–1.228） | 0.461（0.457–0.658） |
| 先頭を A と B で交替し、937 行ごとに A から再開 | 1.479（1.404–1.694） | 1.396（1.316–1.434） |
| 5,002 行目から先頭を A に変更 | 1.662（1.609–1.741） | 1.675（1.529–1.729） |
| 末尾 5 桁に連番を振り全件別名 | 18.409（16.827–18.677） | 17.669（14.825–18.461） |

最初の試作では先頭 64 個から条件を選んだ。元の店舗名では従来 0.987（0.905–0.997）ms、
文字列で判定すると 0.497（0.479–0.604）ms、原文のバイト範囲から判定すると 0.471（0.412–0.617）ms。
2 回目は列全体から等間隔で 64 個を取り、元の店舗名で従来 1.189（1.040–1.195）ms、
文字列で 0.918（0.816–1.246）ms、バイト範囲で 0.687（0.678–0.862）ms だった。
3 回目に等間隔の抽出位置だけ同じ名前にすると、従来 1.015（0.983–1.172）ms に対して
等間隔だけでは 2.771（2.509–2.781）ms、先頭の連続 32 個と等間隔 32 個を組み合わせると
0.524（0.475–0.607）ms だった。上表の最終候補は等間隔抽出を 33 個目から始め、重複を避けた。
単独の比較は実装を選ぶためのもので、集計全体における個別の寄与は測っていない。

## 測定方法と再現

2026-12-26、WSL2 Linux 6.18.58.1、Core i7-12700、論理 CPU 8。
rustc 1.100.1、Python 3.14.4、Polars 2.2.0、R 4.5.2、data.table 1.17.0。
Yulang は release、syntax と mimalloc が有効、JIT は無効。
[比較スクリプト](compare.py)がプロセスを 1 つずつ動かし、ライブラリの並列数を 1 に制限する。
予熱は表の順に各 1 回、本測定は 1 周ごとに逆順で回す。
[前回](batch.md)で 5 処理系の比較と新旧だけの比較で傾向が分かれたため、今回は初めから両方を採用した。
共用マシンでの観測であり、起動込みの性能や他の入力に対する優劣はこの比較からは分からない。

時間とメモリ確保の比較は `ae8c491d78` を基準に、下の記録の直前の 2 コミット分の差分で再現できる。
実測では新旧とも既存の release ビルド先を別々に複製し、
`cargo clean --release -p yu-core` 後にそれぞれのコアを再ビルドした。
並行して入った標準ライブラリなどの変更はこの速度比較に含めていない。

```sh
h=notes/verification/register-throughput/groups/mixed
work=$(mktemp -d)
git worktree add --detach "$work/before" ae8c491d78
git worktree add --detach "$work/after" ae8c491d78
record=$(git log -1 --format=%H --diff-filter=A -- "$h/keys.jsonl")
git diff "$record~3" "$record^" -- crates/yu-core/src "$h" | git -C "$work/after" apply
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
python -B "$h/allocations.py" "$before" "$after" --rows 60000 --seed 16002 > "$work/keys-allocations.jsonl"
python -B "$h/compare.py" "$before" "$after" --paired --samples 15 --cpu 8 --rows 60000 --seed 16002 > "$work/keys.jsonl"
python -B "$h/compare.py" "$before" "$after" --paired --yulang-only --samples 63 --cpu 8 --rows 60000 --seed 16002 > "$work/keys-paired.jsonl"
```

キーの分布ごとの試作と確保量・CPU サンプルを速度比較から分け、
前回結果が分かれた 2 通りの計測で改善の方向を確かめるため、承認済みの拡大枠（20 起動、計 10 分以内）で
**19 起動、合計約 69 秒** を使った。番号付けの予備比較 4 起動（約 6 秒）、
確保の計数 3 起動（約 22 秒）、CPU サンプル 3 起動（約 1 秒）、
5 処理系の比較 6 起動（約 22 秒）、新旧の比較 3 起動（約 18 秒）。
実行を制御する親も計上し、事前のビルドと計時を伴わない動作検査は除いた。

## 正しさの検査

- 単体 113 件を通過し、既定で無効の計時用 1 件を除外した。
  64 ビットの全位置と全 2 ビットの組み合わせ、4,096 枠すべての一意性、1〜16 バイトの各位置と長さの違いを検査した。
  途中で幅や先頭部分が変わるキー、末尾が空の列、スライスや間隔のある列も照合した。
- [売上と混在列](verify.py)の 77 件、[整数列](../verify.py)の 49 件、
  [Python と型付きの表の照合](../../../../../tools/stats/check_dataframe.py)の 722 件を通過した。
  追加した 16,384 行のファイルでは、通常の辞書と直接番号を引く表をまたいで
  先頭だけが異なる名前、記号、空の名前、長い名前が現れる場合を調べた。
- [固定入力と実行例](../../verify.py)は新旧で終了状態、標準出力、標準エラーが一致した。
  固定 610 件は型検査成功 317、診断あり 293。現行例 60 件は型検査と実行に成功した。
- 結合 8 ターゲットの 701 件、統計の関連 13 件、書式、依存関係、ワークスペース、
  既定機能なしのコア、Wasm のコンパイル検査を通過した。
  Rust のテスト、既定機能なしと Wasm の検査は `b69e907119` に変更を載せた状態で、CLI の検査は速度比較と同じ組で行った。
  全テスト、JIT、AVX2 のない実機、Wasm の実行と速度は未検証。

```sh
export YULANG_CACHE=off
python3 -B "$h/verify.py" "$before" "$after"
python3 -B tools/stats/check_dataframe.py "$after"
python3 -B "$h/../verify.py" "$before" "$after"
python3 -B "$h/../../verify.py" "$before" "$after"
git worktree add --detach "$work/checked" b69e907119
git diff "$record~3" "$record^" -- crates/yu-core/src | git -C "$work/checked" apply
cd "$work/checked" || exit 1
export CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked -p yu-core --features syntax --lib -- \
  primitive::columns primitive::fields lists::fields lists::replace value::rows word_tests:: \
  vm::sum::fill host::text:: binary64_display branch::vm::tests:: lists::walk lists::equality --test-threads=2
cargo test --locked -p yu-core --features syntax --test cps_runtime --test cli_cps \
  --test script_nested_columns --test script_text --test script_arrays --test script_list_view \
  --test script_lists --test script_window_host --no-fail-fast -- --test-threads=2
cargo test --locked -p yu-core --features syntax --test script_stats -- \
  missing_columns streaming_groups csv_ repeated_row_indices factor numeric_tables table_and_mask_shape group_indices --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
cargo check --locked -p yu-core --no-default-features
cargo check --locked -p yu-playground --target wasm32-unknown-unknown
```
