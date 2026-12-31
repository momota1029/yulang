# 連続したメソッド選択と呼出し時の引数照合

2026-12-31。[設計と境界](../../design/2026-12-22-inference-cost.md)。
対象は `check` で通常の型推論が動く部分。ディスクキャッシュと実行用の
命令の再利用を除いた。標準ライブラリを埋め込んだ配布ビルドの測定は含まない。

## 何を数えるか

`solve_body` のメソッド選択で作る仮のグラフの数と、その時点での値ポートの
延べ数を数えた。既定値などの別の試行や最終の検査を含まない。連鎖をまとめると、
その候補を作るために一度グラフを複製する。最終の検査を通ったグラフはそのまま使う。
棄却された場合には元のグラフから再開する。各本体で候補の検査は高々一度である。

例えば、`s.split ","` と `.join ","` を交互につなぐと、従来は先頭から一つずつ
選択し、次の受け手を見るために成分全体を解き直す。直接つながる未決定の
残り k 個を処理できれば、k 回の仮計算が不要になる。候補の作成には受け手と
宣言の組を k 個記録し、与えられた引数に対応する矢印を順にたどる。
通常の引数や効果の検査、解決後の受け手の照合は残る。独立した式や分岐を
またぐ場合などはこの短縮の対象外。合計の計算量が線形になるとは限らない。

`Input::bind` では、関数単位の適用条件を通過した呼出しの数と、引数のパターンを
開く回数を数えた。新しい経路は関数の定義ごとに、引数の名前と注釈の情報を一度だけ
取り出す。呼出しごとに表の照会が一回増え、検査の間は定義とその情報を保持する。
一回しか呼ばない関数にはこの費用が残る。実引数の形と注釈の一致を調べる回数は
パターンを開く回数とは別である。

## 計測条件

基準は `d4f8655837`、比較先は同じ版に `c11872a0d8..db3ba4db88` の
`crates` の差分だけを適用したもの。並行して入った実行系の変更は両方から除いた。
[統計と組版の原稿](../2026-12-30-embedded-headers/report.yu) 204 バイトを
`YUAMI_CACHE=off` の新規プロセスで検査した。Linux x86_64、WSL2、Core i7-12700、
rustc 1.100.1、dev、デバッグ情報なし、`syntax,pdf`。どちらにも[同じ計数処理](count.py)
を入れた。コマンドは[実行手順](replay.sh)と[比較スクリプト](pairs.py)を参照。

最初に基準版を 2 回起動した。1 回は CPU のサンプリング、もう 1 回は
読取りの位置別の調査で、いずれも集計から除外した。追加の予熱は行わず、
論理 CPU 12 に固定して順序を交互に 3 組測った。実時間は子プロセスの
開始から終了まで、CPU 時間は子のユーザー時間とシステム時間の和。
計 8 起動、6 回の実時間の合計は 70.22 秒。最初の 2 回の上限は
それぞれ 90 秒と 60 秒で、合わせても 4 分以内。ビルド時間は含まない。
リポジトリ直下で `bash notes/verification/2026-12-31-companion-chain/replay.sh 12`
を実行すると比較の 6 回を再現できる。

## 結果

[全 3 組](mixed.tsv)。時間は中央値と最小値〜最大値、回数は全組で一致した。

| 対象 | 前 | 後 |
| --- | ---: | ---: |
| 実時間（ms） | 12,895.845（12,370.609〜12,973.100） | 10,673.225（10,263.398〜11,043.298） |
| CPU 時間（ms） | 12,714.643（12,227.282〜12,860.157） | 10,597.908（10,201.919〜10,916.208） |
| 仮のグラフの検査 | 384 | 367 |
| 対象ポートの延べ数 | 65,881 | 63,585 |
| 引数の照合を試みた呼出し | 12,732 | 12,732 |
| 引数のパターンを開いた回数 | 21,892 | 168 |

この開発ビルドでは全組で時間が短縮し、実時間の中央値で 17.2%、CPU 時間の
中央値で 16.6% 減った。仮のグラフの検査は 4.4%、引数のパターンを開いた回数は
99.2% 減った。二つの変更による時間差の内訳は測っていない。別のビルドが
同時に稼働し、計数そのものにも費用がかかる。配布版や他の入力での短縮率は不明。

## 検証

`c11872a0d8` へ載せ直した `db3ba4db88` で実行した。`crates` 以下の今回の
変更については載せ直し前後で同一のパッチであることを確認した。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo test --locked -p yu-core --features syntax,pdf --lib -- apply::dag:: companion_chain:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --lib -- rows:: apply::dag:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_rows --test script_methods --test script_text --test script_lists --test script_nested_columns -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_stats -- bioc_pca_graphics::a_panel bioc_affinity::apply_damping bioc_vectors::integer_lengths bioc_dmm::empty_observation weights::discrete_median stationarity::adf_compares --test-threads=2
```

重点テストは 15 件成功、計測用の 1 件は既定で除外。
この集合を含めたライブラリの抽出テストでは 323 件成功、16 件除外。
結合テストは `script_rows` 1,210 件、`script_methods` 12 件、
`script_text` 49 件、`script_lists` 243 件、`script_nested_columns` 95 件が成功。
統計の抽出テストを含め、重複を数えず 1,938 件成功。全テストの実行はしていない。
仮引数の初回の照合で
実引数が共有できない場合、型注釈の括弧、長さの異なる連鎖、同名のレコード項目、
引数のないメソッド、末尾の誤った引数を含む。失敗時は通常経路と診断全体を
比較した。`script_stats` は過去に回帰のあった 6 件を実行してすべて成功。
ワークスペースの検査で既存の `Priced` と `letter` に未使用の警告が出た。

```sh
cd lean
LEAN_NUM_THREADS=2 lake build --wfail Yulang.CompanionChain
{ echo 'import Yulang.CompanionChain'
  grep -F '#print axioms Yulang.CompanionChain.' Audit.lean
} | lake env lean --trust=0 -DwarningAsError=true --stdin
```

`agree` と `checked_eq` の公理依存は `propext`、`Classical.choice`、`Quot.sound`。
通常の選択で先頭だけが選択可能で、その受け手とメソッドが候補のものに一致する
という各段階の条件を置いた結果。実装の判定がこの条件を満たすことや
型推論全体を検証したものではない。Lean の全体ビルドと全定理の公理監査は未実施。

## CLI の照合方法

計数を入れていない `d4f8655837` と変更後の CLI を使う。ビルドごとに
専用のディレクトリへ `cargo build --locked -p yu-core --features syntax,pdf --bin yuami`
で用意する。実際の照合には、後者として同じ機能指定で結合テストをビルドした
ときの CLI を使った。両方の最適化が入り、計数用の関数が入っていないことは
シンボル表でも確認した。

```sh
python3 notes/verification/2026-12-31-companion-chain/chains.py "$before" "$after"
python3 notes/verification/2026-12-30-pure-call-dag/equivalence.py "$before" "$after"
```

[連続呼出し等の 12 例](chains.py)は `check --types` と `run`、
[標準ライブラリの利用例と負例](../2026-12-30-pure-call-dag/equivalence.py)は
`check` と `check --types` の組で比較する。どちらもキャッシュを無効にし、
終了コード、標準出力、標準エラーを照合する。公開宣言のない例は
`check --types` の表示が空になるため、内部の型情報すべての比較にはならない。

12 例 24 通りと、PCAtools、時系列統計、組版、統計入りの原稿、
警告・エラーを含む 11 例 22 通りの計 46 通りが一致した。
