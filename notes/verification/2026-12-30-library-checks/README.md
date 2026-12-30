# 配布ライブラリの検査結果を別の利用側で読む費用

2026-12-30、`3c2e271133`。[初回検査の更新計画](../../design/2026-12-22-inference-cost.md)
の第 2 項。導入済みの版を使う場合、ソース照合と復元の費用を含めて
型推論を省く効果があるかを調べた。

## 手順

WSL2 Linux x86_64、rustc 1.100.1、dev、`syntax,pdf`。実行は CPU 3 に固定した。
[check.py](check.py) は一時領域に `cost` 1.0.0 を一度導入する。直下の
`main.yu` は子を宣言して `f0` を再公開する。子には
`pub f0 (x:int) = x+1` から `pub f511 (x:int) = x+512` までの 512 関数がある。
利用側は同じディレクトリでファイル名と `f0` の引数を毎回変える。

```sh
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked -p yu-core --features syntax,pdf --test cli_realms -- --test-threads=2
time taskset -c 3 python3 notes/verification/2026-12-30-library-checks/check.py "${CARGO_TARGET_DIR:-target}/debug/yuami"
```

同じバイナリの `yuami check` を、同じ入口ごとに `YUAMI_CACHE=off` と
`on` で一度ずつ起動した。ウォームアップ 1 組、計測 3 組で順番を交替した。
計 8 回の検査。準備と後片付けを含めて 1.161 秒。全件で正常終了し標準出力も
診断も空だった。最初の組で 44,148 バイトの `.yuf` が一つできた。
人為的に古くしたファイル更新時刻は計測中に変わらなかった。

| 利用側の検査 | 1 回目 (ms) | 2 回目 | 3 回目 | 中央値 | 範囲 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 毎回推論 | 138.16 | 153.58 | 146.27 | 146.27 | 138.16–153.58 |
| 検証済みの型を復元 | 58.91 | 62.03 | 61.86 | 61.86 | 58.91–62.03 |

この入力で検査時間の中央値が約 58% 短くなった。利用側の式、依存関係の
解決、配布物の照合、構文解析、ヘッダー収集は毎回処理する。対応する宣言群で
制約を再度解く作業を、ファイルと探索履歴の比較、認証、型と数値表現の
読み戻しに置き換えた。保存時は宣言ごとに順に書き、非対応の宣言か
4 MiB の上限で中止する。復元時は全件成功するまで宣言に適用しない。

一つの入力規模での観測である。保存に失敗する群には照合や保存の試行分の
費用が加わり得る。初回の保存、配布時の追加費用、同梱の `std::float`、
統計ライブラリや release ビルドでの短縮率はこの計測からは分からない。

## 検証の範囲

`cli_realms` 54 件と以下の 24 件が通過した。テストの期待値変更はない。
`use std::bioc::missing::*` と `say 1` だけのファイルもキャッシュ無効で
`1` を出力した。

```sh
cargo test --locked -p yu-core --features syntax,pdf --lib -- text::interfaces::tests rows::portable:: representations::portable:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_modules --test cli_cps --test cps_runtime -- band:: float_methods cache::a_warning_is_repeated cache::transitive_body cache::inline_module cache::invocation_depth cache::a_shared_store --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_stats -- bioc_affinity::apply_damping bioc_dmm::empty_observation bioc_pca_graphics::a_panel weights::discrete_median --test-threads=1
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
```

末尾 3 コマンドも成功。ワークスペース検査に未使用の `Priced` と
`letter` の警告が残る。全テストと Wasm ターゲットの検証は行っていない。

Lean は `lean/` で `lake build --wfail Yulang.ModuleInterfaceCache` を実行。
対象モジュールを import する監査ファイルに対して `lake env lean --trust=0`
で `#print axioms` を実行した。新しい `Publication.local_exact` は
`propext`、`Publication.published_exact` は `propext` と `Quot.sound` に依存する。
Lean 全体のビルドと全公理監査は対象外。

## 独立した関数と再検査が必要な関数の混在

後続の変更に対して [mixed.py](mixed.py) で前回版 `6ef3b3bb20` と
`452b096cda` に今回の変更を適用したビルドを比較した。後者のベースに
追加されたのは Web と README の変更だけである。上と同じ dev 設定で
両方ともキャッシュを有効にし、プロセス、引数、入口ファイル、解決する版を
そろえた。前回版が保存できなかった入力で、選別と復元の費用を含めて
再検査を減らす効果があるかを調べた。

```sh
# 各リビジョンを別々にビルドして実行ファイルを保存する
CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked -p yu-core --features syntax,pdf --bin yuami
time taskset -c 3 python3 notes/verification/2026-12-30-library-checks/mixed.py "$before" "$after"
```

子ファイルには `int` の加算 128 個、未注釈の乗算 128 個、`float` の
二乗 128 個、別関数への呼び出し 64 個、組を返す関数 64 個を置く。
親はそのうち 4 個を再公開する。利用側の関数から呼び出し、結果を
変数に束縛する。毎回利用側のファイル名と実引数を変更した。

| `yuami check` | 1 回目 (ms) | 2 回目 | 3 回目 | 中央値 | 範囲 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 前回版 | 381.64 | 352.44 | 390.85 | 381.64 | 352.44–390.85 |
| 成分ごとの復元 | 173.45 | 196.07 | 198.79 | 196.07 | 173.45–198.79 |

ウォームアップ 1 組と計測 3 組で毎回順番を入れ替えた。計 8 回の検査と
準備・後片付けで 3.290 秒。全件成功。前回版では記録なし、今回版では
38,740 バイトの記録ができ、計測中は書き換わらなかった。この混在例で
中央値は約 49% 短くなった。候補の抽出とスロットは関数数に比例し、
数値表現の位置は関数本体の構文木を一方向にたどって復元する。
標準ライブラリ本体の初回読み込みや他の入力での効果はこの比較の対象外。

### 回帰検査の変更点

未注釈の加算が残ると保存しないという初版の内部テストを、
制約を保ったまま別の引数型で解き直す検査に拡張した。別の関数が
保存できない場合も全体を保存しないという初版の内部条件は、対応する
成分だけを復元し残りの検査を続ける条件に変更した。関連結果が未確定な
除算は引き続き通常検査とする。キャッシュの有無を変えて、出力、終了状態、
未使用関数や初期化前参照も含む診断を比較する。実際の
`lib/std/stats/numeric.yu` を変更せず外部ライブラリの子として導入する
テストを含む。

### 混在に対する検証の範囲

回帰テストは `26bcb42d79` の処理系について次の範囲を確認した。単体 16 件、
`cli_realms` 61 件、`script_order` 29 件と、CLI・実行系・モジュールの
選択した 19 件が通過した。単体テストをビルドした後に、並行して追加された
組版変更を含むビルドで結合テストを実施した。

```sh
cargo test --locked -p yu-core --features syntax,pdf --lib -- rows::portable:: representations::portable:: rows::checkpoint::tests rows::retry:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test cli_realms --test script_order -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_modules --test cli_cps --test cps_runtime -- band:: linked_headers_precede initializer grouped_star float_methods cache::transitive_body cache::inline_module cache::invocation_depth cache::a_shared_store --test-threads=2
```

別に、同じ導入済みライブラリを呼ぶ 25 個の短いプログラムで、前回版の
キャッシュ無効時と今回版の有効時・無効時を比較した。配列の書き換え、
`case` による分解、`list any`、数値型を変えた呼び出し、不正な引数を含む。
18 件の成功と 7 件の拒否で、終了状態・標準出力・標準エラーがすべて一致した。

`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`
も成功した。最後の検査で組版側に未使用の `Priced` と `letter` の警告が出た。

`lake build --wfail Yulang.ModuleInterfaceCache` と、対象モジュールを
import した監査ファイルへの `lake env lean --trust=0` が成功した。
`Yulang.ModuleInterfaceCache.Scheduled.sparse_exact` が使う公理は
`propext` だけである。[証明の前提と適用範囲](../../design/2026-12-22-inference-cost.md)
を参照。全テスト、Wasm ターゲット、Lean 全体のビルドと全公理監査は対象外。

## 呼び先のある関数の再利用

別の関数に渡す数値型や制約を復元する費用を含めても、呼び出す側の
再検査を省く効果があるかを調べた。比較用のビルドは `2ebd8d8ef5` と、
そこに外部ライブラリの復元（`092d40d7b4` の `crates/` の差分）を反映したもの。
同梱の整数関数と並行して入った実行系の変更は比較に含めていない。
両者とも上記の dev 設定で `syntax,pdf` を有効にした。

```sh
# 比較用に保存した二つの実行ファイルを指定する
time taskset -c 3 python3 notes/verification/2026-12-30-library-checks/mixed.py --calls "$before" "$after"
```

[mixed.py](mixed.py) の `--calls` では 128 組を作る。各組に未注釈の
加算、加算関数を呼ぶ関数、その関数を二重に呼ぶ関数を置き、呼び先を
後から宣言する。偶数番に小数に型を固定した呼び出し、奇数番に組を返す
関数を置く。計 512 関数のうち 320 関数に呼び出しがある。
配布物の親が再公開する 4 関数を、毎回変更した利用側から使う。
両方でキャッシュを有効にし、別のディレクトリに保存した。

| `yuami check` | 1 回目 (ms) | 2 回目 | 3 回目 | 中央値 | 範囲 | 記録 (バイト) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 独立した関数だけ | 212.46 | 214.75 | 178.66 | 212.46 | 178.66–214.75 | 22,599 |
| 呼び先も照合して復元 | 92.90 | 97.53 | 87.08 | 92.90 | 87.08–97.53 | 59,186 |

ウォームアップ 1 組と計測 3 組で、組ごとに実行順を交替した。検査は合計
8 回、準備と後片付けを含めて 1.655 秒。全件成功し、両版の記録の更新時刻は
ウォームアップ後に変化しなかった。この例で中央値は 56.3% 短くなった。
保存量は増えている。比較の対象は別プロセスの利用側の検査時間であり、
配布時の検査や初回の保存、実行時間、release ビルドの差は測っていない。

通常の成分分解と解決済みの参照の列を共有する。復元の可否の判定は候補数と
直接参照数に比例し、推移的な呼び先を列挙しない。保存時に関数ごとに
呼び出し位置をソートし、各呼び出しの辺と個別の判定を保存する。
以前の型情報を全関数ぶん複製して保持することを避けるため、保存用の
グラフは一関数ずつ符号化する。

### 検証の範囲

逆順の宣言、同じ関数への複数の呼び出し、異なる二つの呼び先、型を
小数に固定した呼び出しは、再利用した本体をテストで直接照合した。
`plus(x) + minus(x)` の右辺では名前の先頭と式の先頭が異なる。
この場合にも位置の照合で再利用を逃さないことを確認した。
再帰や保存できないスカラー関数を呼ぶ側は、依存のない関数と切り分けて
通常検査に戻る。容量超過時に前回の記録が保持されることも確認した。

別に導入した関数群を使う 40 例について、変更前のキャッシュ無効時、
変更後の無効時と有効時で終了状態・標準出力・標準エラーが一致した。
26 例が成功し、14 例が拒否された。引数型の変更、名前の隠蔽、
`list any`、配列の更新、`case` による分解、異なる長さの組の射影、
標準整数関数を含む。`list any` を使う例への切り替えとその直後の入力で
記録の更新があった。40 例すべてが同じ記録を使うという主張は含まない。

`script_order` の既存の区別を維持した。未注釈の関数に残った加算の
制約は使用時に確認する。結果に `int` を指定したときはその場で確認する。
既存の出力・診断の期待値は変更していない。

`35039d73d8` に今回の変更を適用し、以下の 158 件がすべて成功した。
同梱側は `std::int` の全 10 関数を通常の検査と比較した。型と制約、
数値表現の辺・フラグと位置、代表例の出力と不正引数の診断を含む。

```sh
cargo test --locked -p yu-core --features syntax,pdf --lib --test script_modules --test cps_runtime --test cli_cps -- rows::imported:: cache::functions:: cache::tests:: rows::portable:: representations::portable:: rows::checkpoint::tests rows::retry:: text::interfaces::tests:: integer_helpers_use_signed integer_division_truncates standard::int_module standard::an_unread_function standard::reading_a_function_as_a_value float_methods band:: linked_headers_precede initializer grouped_star cache::transitive_body cache::inline_module cache::invocation_depth cache::a_shared_store --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test cli_realms --test script_order -- --test-threads=2
```

単体 41 件、`cli_cps` 8 件、`cps_runtime` 6 件、`script_modules` 10 件、
`cli_realms` 64 件、`script_order` 29 件。
`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
`cargo check --locked -p yu-core --lib --target wasm32-unknown-unknown --features syntax`
も成功した。ネイティブ版と Wasm 版の検査で組版の `Priced` と `letter` の
未使用警告が出た。

`lake build --wfail Yulang.ModuleInterfaceCache` と、対象の公理を表示する
ファイルへの `lake env lean --trust=0` が成功した。
`Yulang.ModuleInterfaceCache.Scheduled` の `closed_none_iff` と
`dependent_exact` が使う公理は `propext`、`Classical.choice`、`Quot.sound`。
[設計と証明の範囲](../../design/2026-12-22-inference-cost.md) を参照。
Rust 実装と定理の完全な対応、全テスト、Lean 全体のビルドと公理監査、
Wasm の実行は対象外。

公開前に `ac2ac5e54e` までの実行系の変更を取り込んだ。今回変更した
推論・検査モジュールに差分がないことを照合し、
`cargo test --locked -p yu-core --features syntax,pdf --test cli_realms -- interfaces:: --test-threads=2`
の 15 件、上記の書式・依存グラフ・ワークスペース検査、Lean の対象ビルドと
公理の照合を再実行した。すべて成功した。
