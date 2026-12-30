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
