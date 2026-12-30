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
