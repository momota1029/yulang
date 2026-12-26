# 6 万行の売上集計でファイルと数値列の読み取りを短縮

[6 万行の売上集計](table.yu)で、実経過時間の中央値が **10.057 ms から 7.780 ms** に短縮した。
変更後は最短 6.422 ms、最長 9.570 ms で、15 回すべてが 10 ms 未満だった。今回の目標の 5 ms 台には届かなかった。

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) |
| --- | ---: | ---: |
| Yulang 変更前 | 10.057（7.828–19.350） | 9.026（7.794–18.742） |
| Yulang 変更後 | 7.780（6.422–9.570） | 6.990（6.346–8.659） |
| Rust | 10.307（8.508–15.133） | 10.021（8.439–14.428） |
| Polars | 18.440（14.439–31.649） | 16.198（14.427–20.998） |
| R data.table | 31（24–40） | 29（24–37） |

実経過時間の中央値は変更前より 22.6%、Rust より 24.5%、Polars より 57.8%、R data.table より 74.9% 短かった。
同じ周で比較すると、変更前より短かったのは 15 回中 14 回、今回の Rust、Polars、R の実装より短かったのはそれぞれ 15 回だった。
割合は丸める前の値から計算した。

[全試行の記録](scan.jsonl)から、予熱 1 回を除く 15 回の中央値（最小–最大）を示した。
毎回ファイルを開いてから全店舗の結果をメモリ上に整形するまでを測った。
起動、コンパイル、試行間の待機、検算は含めていない。
Yulang は新旧とも全試行で `script` を使った。入力と期待出力は前回と同じハッシュで、
予熱を含む 80 試行すべての出力が、別途整数で集計した 36,775 バイトの正解に一致した。
[Rust](resident.rs) は既知の 3 列を直接集計し、[Polars](polars.py) と [R data.table](groups.R) は列型を指定した。
Yulang は文字列の表を作ってから必要な列を取得する。

## 時間のばらつき

予熱の実経過時間は変更前 49.277 ms、変更後 46.596 ms だった。
予熱直後の本測定 1 回目で、変更前は実経過時間 19.350 ms のうちシステム時間が 11.303 ms、
軽微なページフォルトが 975 回だった。変更後の同じ周では 8.880 ms、0.432 ms、469 回だった。
ディスクからの読み込みを伴うメジャーページフォルトは新旧とも本測定中に記録されなかった。

変更後の最長は 11 回目で、実経過時間 9.570 ms、CPU 時間 8.220 ms、軽微なページフォルト 0 回だった。
今回の変更前では予熱直後にカーネル内の処理時間が長かったが、ページフォルトだけで各回の差を説明することはできない。
[前回](fill.md)の 136.700 ms の試行にはこれらのカウンタがなく、原因は特定できていない。

| 処理系 | ユーザー時間 (ms) | システム時間 (ms) | 軽微なページフォルト (回) | 非自発的な切り替え (回) |
| --- | ---: | ---: | ---: | ---: |
| Yulang 変更前 | 7.974（6.787–9.123） | 0.129（0.000–11.303） | 0（0–975） | 3（0–8） |
| Yulang 変更後 | 6.658（3.339–8.234） | 0.000（0.000–3.306） | 0（0–469） | 2（1–6） |
| Rust | 9.231（6.328–14.437） | 0.322（0.000–3.066） | 1（0–9） | 2（1–8） |

[実行用のプログラム](resident.rs)は時計を読む区間の直前と直後に Linux の `getrusage` を呼び、
プロセス全体の差分を記録する。時間の内訳の分解能は 1 µs で、時計を読む処理も含むため、
合計は CPU 時間とわずかに異なる場合がある。ここでも 15 回の中央値（最小–最大）を示した。

## メモリ確保

確保と再確保の回数はほぼ同じで、要求バイト数の合計は **31.3%** 減った。
この入力ではファイル全体のコピー 1,361,078 バイトと、セル位置の記録に使う領域を削減した。

| Yulang | 確保 | 再確保 | 合計 | 要求バイト数 |
| --- | ---: | ---: | ---: | ---: |
| 変更前 | 5,223 | 32 | 5,255 | 6,851,665 |
| 変更後 | 5,216 | 33 | 5,249 | 4,710,511 |

[計数用プログラム](allocations.rs)を[別に実行](allocations.py)し、新旧各 1 回の
[確保の記録](scan-allocations.jsonl)を取得した。対象はコンパイル後の `run_with_args` だけで、
mimalloc に渡すゼロ初期化も確保に含め、再確保は新しいサイズ全体を計上した。
この合計はピークメモリを示さない。両方の出力を照合し、速度比較では計数を無効にした。

## 変更と適用範囲

[入力と処理内容](README.md#比較する仕事)と [Yulang の集計プログラム](table.yu) は[前回](fill.md)と同じ。
ファイル、列、集計結果は毎回作り直す。文字列キーと小数 2 列を含む 60,000 行から、
初出順の 1,000 店舗の件数、数量、売上を求める。

- [ファイルの読み込み](../../../../../crates/yu-core/src/effect/nominal/syntax/script/host/text.rs)では、
  通常ファイルで長さの見積もりが 64 KiB 以上 16 MiB 以下なら、ゼロ初期化した共有領域に直接読む。
  実際の長さが一致し、末尾と UTF-8 を確認できた場合だけ、同じ領域を VM の文字列として渡す。
  短くなったファイルは実際に読んだ部分だけを使い、長くなったファイルは読み込んだ先頭に残りをつなぐ。
  いずれも同じファイルを使い、途中の境界で UTF-8 の文字を分断しない。
  この範囲外では通常の読み込みを使うため、長さを調べる分が余計になる場合がある。
  [標準ライブラリの load と read_text](../../../../../lib/std/io/file.yu) が扱う成功と失敗の区別を保つ。
- [表の判定](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/rectangle.rs)では、
  引用符を含む入力を先に除く。[空白の除去が不要な表](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/rectangle/plain.rs)は、
  4 KiB 以上、長さが 2³² − 1 バイト未満の ASCII 入力で、1 バイトの区切りと LF を 64 バイトごとに調べる。
  x86-64 では SSE2 で制御文字、空白、非 ASCII も同時に検出する。
  空行や末尾の CR などがあれば既存の処理に戻る。区切りだけの行や空の項目は残す。
  末尾が LF で終わらなければ最後の区切りを補った位置を使う。
  [FieldBoundary](../../../../../lean/Yulang/FieldBoundary.lean) と
  [NestedColumns](../../../../../lean/Yulang/NestedColumns.lean) の区切りと行幅を保つ。
- [セルの位置](../../../../../crates/yu-core/src/recursive/branch/vm/lists/fields.rs)は、
  この表では各セルの先頭と全体の終端を 32 ビットで保持する。区切りが 1 バイトなので、
  次の先頭から 1 を引けば終端が得られる。見出しを含む 180,003 セルで
  1,440,024 バイトから 720,016 バイトになる。配列の未使用容量は含めていない。
- [必須の数値列](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/numbers.rs)は、
  長さが 2〜8 バイトで、元の文字列の先頭からセル末尾まで 8 バイト以上あれば、
  末尾にそろえた 8 バイトを読み、先行する項目や区切りをマスクする。
  [短い十進数の変換](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/numbers/short.rs)は
  数字を検査してから 2 桁ずつの組を作り、交互の組に異なる桁の重みを掛けて足す。
  仮数と 10 のべきはこの範囲では binary64 で正確に表せる。
  整数は除算を省き、小数は 1 回の除算で丸めてから符号を付ける。
  欠損や規格外の入力の処理と診断順は[従来の変換](../../../../../lib/std/stats/table.yu)に任せる。
- [文字列キーの番号付け](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/levels.rs)では、
  12,288 行以上の列で 16 バイト以下のキーを探索するとき、既存の 4,096 枠で連続する最大 4 枠を使う。
  登録済みの枠は動かさず、全バイトが一致したときだけ番号を再利用する。
  4 枠で収まらないキーは従来の辞書で扱う。重複する短いキーが多ければ辞書を引く回数が減る一方、
  混雑時には比較が最大 3 回増える。[BiocFiles.level_codes](../../../../../lean/Yulang/BiocFiles.lean)
  と同じく順番は初出順で、辞書の走査順に依存しない。

列数と式を固定し、辞書の照合を平均定数回とすると、入力バイト数、行数、出力サイズの和に比例する。
入力全体とセルの位置を保持する。途中で新しい表の判定に失敗すると、通常の処理で同じ範囲を再び調べる。
各変更の寄与を個別には測っていない。核との対応は処理の説明であり、Rust 実装の等価性は未証明。
Lean の変更、実行、公理監査は行っていない。

## 測定方法と再現

2026-12-26、WSL2 Linux 6.18.58.1、Core i7-12700、論理 CPU 8。
rustc 1.100.1、Python 3.14.4、Polars 2.2.0、R 4.5.2、data.table 1.17.0。
Yulang は release、syntax と mimalloc が有効、JIT は無効。
[比較スクリプト](compare.py)がプロセスを 1 つずつ動かし、ライブラリの並列数を 1 に制限する。
予熱は表の順に各 1 回、本測定は 1 周ごとに逆順で回す。
[前回の初回 3 回](fill.md)で振れ幅が大きかったため、今回は初めから前回の追加測定と同じ 15 回に固定した。
共用マシンでの観測であり、起動込みの性能や他の入力に対する優劣はこの比較からは分からない。

変更前の CPU サンプルには直前の `907db9b02f` のビルドを使用。
[前回と同じ方法](fill.md#再現方法)で `--check` の実行回数だけを 64 回にし、
各回の出力を確認した。`perf record -e cpu-clock:u -F 3000` で 1,692 件を取得。
必須の数値列に 389 件、ASCII 表の走査に 185 件、キーの番号付けに 151 件、
`memmove` に 78 件が帰属した。変更後は 1,532 件中、必須の数値列に 306 件、表の判定に 119 件、
キーの番号付けに 182 件、`memmove` に 22 件が帰属した。両版でインライン化と関数ごとの集計範囲に
違いがあり、サンプル数から個別の最適化の効果を切り分けることはできない。
いずれもプロセスの準備を含む。損失は 0 件で
`/proc/schedstat` を読めない警告があった。

時間とメモリ確保の比較には新旧とも `6d016cefc3` を基準にビルドした。
計測対象は下の記録の直前までの 9 コミット分の差分を適用すると再現できる。
実測では両方とも既存の release 依存物を複製し、`cargo clean --release -p yu-core` 後にコアを再ビルドした。

```sh
h=notes/verification/register-throughput/groups/mixed
work=$(mktemp -d)
git worktree add --detach "$work/before" 6d016cefc3
git worktree add --detach "$work/after" 6d016cefc3
record=$(git log -1 --format=%H --diff-filter=A -- "$h/scan.jsonl")
git diff "$record~10" "$record^" -- crates/yu-core/src "$h" | git -C "$work/after" apply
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
python -B "$h/allocations.py" "$before" "$after" --rows 60000 --seed 16002 > "$work/scan-allocations.jsonl"
python -B "$h/compare.py" "$before" "$after" --paired --samples 15 --cpu 8 --rows 60000 --seed 16002 > "$work/scan.jsonl"
```

予熱直後の変動を調べ、計数の負荷を速度比較から切り離すため、承認済みの拡大枠で 15 起動、合計約 69 秒を使った。
CPU サンプルは各版で 3 起動ずつ（各約 1 秒）、メモリ確保の調査は親と子で 3 起動（約 29 秒）、
時間比較は親と子で 6 起動（約 38 秒）。事前のビルドと計時を伴わない動作検査は除く。

## 正しさの検査

- 単体 106 件を通過し、既定で無効の計時用 1 件を除外した。
  遅い読み取り、途中での割り込み、ファイル末尾と長さの不一致、UTF-8 の途中で切れた文字、
  不正なバイトと読み取りエラーの優先順位を検査した。表では 5 種類の区切り、64 個のバイト位置、
  256 通りのバイト値を組み合わせて SIMD と逐次判定を照合し、空の項目や改行のない末尾も調べた。
  数値は小数点の位置を変えた符号付き・符号なしの入力で従来の変換とビット単位で照合した。
- [売上と混在列](verify.py)の 68 件、[整数列](../verify.py)の 49 件、
  [Python と型付きの表の照合](../../../../../tools/stats/check_dataframe.py)の 512 件を通過した。
  新しい検査は 65,535、65,536、65,537 バイトの正しい表、最後の行だけに非 ASCII 文字を含む表、
  末尾で UTF-8 が壊れる入力と行幅が崩れる入力を含む。
- [固定入力と実行例](../../verify.py)は新旧で終了状態、標準出力、標準エラーが一致した。
  固定 610 件は型検査成功 317、診断あり 293。現行例 60 件は型検査と実行に成功した。
- 結合 11 ターゲットの 768 件、統計の関連 110 件、書式、依存関係、ワークスペース、
  既定機能なしのコア、Wasm のコンパイル検査を通過した。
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
  vm::sum::fill host::text:: binary64_display branch::vm::tests:: lists::walk lists::equality --test-threads=2
cargo test --locked -p yu-core --features syntax --test cps_runtime --test cli_cps \
  --test script_nested_columns --test script_text --test script_arrays --test script_list_view \
  --test script_lists --test script_file --test script_file_at --test script_file_chunks \
  --test script_ambient --no-fail-fast -- --test-threads=2
cargo test --locked -p yu-core --features syntax --test script_stats -- \
  missing_columns streaming_groups csv_ repeated_row_indices factor bioc_storage:: dataframe:: \
  table group rejects_invalid_inputs_before_recycling_or_dropping_observations --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
cargo check --locked -p yu-core --no-default-features
cargo check --locked -p yu-playground --target wasm32-unknown-unknown
```

### 公開前の検査

並行して LaTeX 出力と関連テストが更新されたため、`19b76ad2c2` に変更を載せ直し、
`crates/yu-core/src`、`lib/std`、計測用のディレクトリが計測した版と同じであることを
確認した。書式、依存関係、ワークスペースの検査もこの先端で通過した。
