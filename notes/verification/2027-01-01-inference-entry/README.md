# 大規模入力の初回検査と、別スレッドでの標準ライブラリの再利用

2027-01-01。[前回](../2027-01-01-inference-operands/README.md)の「初回」は、同じプロセスで
他の入力を検査した後、新しいスレッドで 1 件ずつ開く操作だった。
今回は先に、検査済みの標準関数の見出しをスレッド間で共有できない状態も測った。

- **見出しの共有前**。3 例の合計の変化率は中央値で −2.50%。5 組中 3 組で短縮。
  割り当ては 28,021 回減った。経過時間の短縮が安定して出るかは分からない。
- **見出しの共有後に新しいスレッドで開く場合**。合計の経過時間が 5 組とも短くなり、
  変化率は中央値で **−32.73%**。CPU 時間も 5 組とも短くなった。
- **同一スレッドでの再検査**。43 入力の合計は 5 組中 3 組で増加し、中央値で +2.06%。
  共有表を作るための一度限りの符号化費用は、再検査が定常状態に入る前に発生する。

対象は通常の Cargo ビルドでの型検査である。配布用の二段階ビルドには
[検査済みの型を埋め込む経路](../2026-12-30-embedded-headers/README.md)がある。
キャッシュのない CLI を毎回別プロセスで起動したときの短縮率は測っていない。

## 比較した版

| 呼称 | 計測時の Git リビジョン | 変更内容 |
|---|---|---|
| control | `602fdfc4890ad5b59e8fb05200d11f98e3bc6e80` | 前回の公開版 |
| final | `8c3354c55434c09084d6807021f7eced30e8fc18` | 制約グラフ、注釈の読み取り、スレッド間の共有。時間と割り当てを測定 |
| compact | `386ace353322e19f36da07f7f4ccb1aa14d436a4` | 共有用の位置の検査をさらに変更。割り当てのみ追加測定 |

時間の数字はすべて control と final の比較である。公開時には並行する変更が先に入ったため、
[復元手順](../2027-01-01-inference-reuse/archive.sh)で公開した差分を元の基準に適用し、
測定時と同じツリー ID になることを検査する。

## 時間

[共有前](first.jsonl)と[通常の順序](final.jsonl)の各組で「候補 ÷ 基準 − 1」を計算した。
両版それぞれの中央値を割った値とは異なる。角括弧内は最小・最大。短縮数は経過時間による。
共有ホストで途中から負荷が上がっており、違う区間同士の絶対時間は比較に使わない。

| 入力と条件 | 基準 ms | 候補 ms | 経過時間の変化 % | 短縮数 / 5 | CPU 時間の変化 % |
|---|---:|---:|---:|---:|---:|
| 見出しの共有前、3 例合計 | 963.12 | 885.99 | −2.50 [−9.35, +8.06] | 3 | −1.52 [−8.61, +8.06] |
| 同 stationarity | 358.07 | 352.59 | −1.53 [−5.13, +9.40] | 3 | −1.53 [−3.00, +6.32] |
| 同 regression | 386.71 | 370.28 | −3.44 [−14.33, +14.04] | 3 | −1.93 [−14.33, +14.05] |
| 同 pcatools | 171.93 | 191.53 | −2.98 [−7.06, +11.40] | 4 | −2.98 [−7.02, +11.40] |
| 通常の順序で新規スレッド、3 例合計 | 1,483.56 | 977.18 | −32.73 [−37.25, −24.20] | 5 | −31.61 [−39.04, −23.55] |
| 同 stationarity | 654.74 | 472.23 | −27.87 [−36.05, −22.76] | 5 | −32.94 [−36.05, −20.06] |
| 同 regression | 557.83 | 294.61 | −32.45 [−49.17, −3.01] | 5 | −32.45 [−50.45, +1.11] |
| 同 pcatools | 302.58 | 212.67 | −21.08 [−55.63, +1.81] | 4 | −21.09 [−55.63, −4.34] |
| 同一スレッドの再検査、43 入力 | 941.60 | 931.36 | +2.06 [−4.35, +15.02] | 2 | +0.77 [−4.72, +10.13] |
| うち大規模 3 例 | 753.19 | 729.51 | +5.23 [−4.02, +22.93] | 2 | +3.30 [−4.00, +18.12] |
| 残りの 40 入力 | 205.46 | 201.85 | −5.48 [−12.98, +7.13] | 3 | −6.66 [−18.13, +7.38] |

1. 共有前は毎回別スレッドで [stationarity](../../../examples/stats/stationarity.yu)、
   [regression](../../../examples/stats/regression.yu)、
   [pcatools](../../../examples/bioc/pcatools.yu) の順に各 1 件を検査して終了する。
   各スレッドでの成功は 1 回なので、見出しを登録する条件に達しない。
   [標準環境](../../../crates/yu-core/src/effect/nominal/syntax/prelude.rs)と
   一度読み込んだライブラリの構文木は同一プロセスで共有する。
   最初の入力で標準プログラムの構文木も初めて開いた 1 組は 382.54 → 395.12 ms だった。
   この 1 組だけから起動直後の効果は判断できない。
2. 次に同一スレッドで従来の 43 入力と別枠 4 入力を検査した後、新規スレッドで 3 例を検査する。
   最初の一巡の regression は同じ統計系の見出しを再利用し、候補で符号化費用を負担する。
   この 1 組は 278.15 → 278.88 ms だった。pcatools は初回の一巡ではまだ登録されない。
   集計対象の最初の反復で登録し、その後の新規スレッドから使える。
3. どちらの区間も最初の組を予熱として除外した。上表の共有後と共有前の差には
   他の変更も含む。共有単独の寄与や、一度だけの符号化時間は分離していない。

## 割り当て

[control](control.csv)、[final](final.csv)、[compact](compact.csv) で各 1 回。
各版とも新しいプロセスで、まず 3 例を別々のスレッドで検査した。次に同じプロセスの
主スレッドで、3 例を含む 43 入力を一巡した。最後の weak は表の集計から外した。
[カウンタ](../2027-01-01-inference-reuse/allocation.py)は再割り当てを新しい大きさで
1 回と数える。要求バイト数は累計であり、同時に確保した量を表さない。

| 区間 | 単位 | control | final | compact | compact の対 control 差 |
|---|---|---:|---:|---:|---:|
| 共有前の 3 例 | 回 | 6,067,098 | 6,039,077 | 6,038,999 | −0.463% |
| 同 | 要求 B | 817,681,099 | 815,031,075 | 815,030,528 | −0.324% |
| 主スレッドの 43 入力 | 回 | 5,979,197 | 6,170,618 | 5,957,300 | −0.366% |
| 同 | 要求 B | 798,882,195 | 820,688,036 | 807,027,695 | +1.020% |
| 同、最後の strings2 の直後 | 生存 B の増分 | 19,495,456 | 20,677,376 | 20,677,376 | +1,181,920 B |

主スレッドの regression で共有用の記録を作った。ここだけで割り当てが
1,367,630 → 1,579,524 回に増えたため、構文位置の保存方法を再検討した。
compact では同じ地点が 1,366,196 回となり、43 入力で final から 213,318 回減った。
記録を保持する費用は残る。生存量は主スレッドの一巡直前からの差であり、表以外の
割り当ても含む。ピークや RSS は測っていない。compact の時間短縮は未確認である。

## 変更と成立条件

- [制約グラフ](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph.rs)では、
  加算の分類後に添字入力がなく、容器の印がすべて List なら、容器の種類を決めるための
  辺を保存しない。形の展開はこの条件を変えない。要素の整合は引き続き各辺で検査する。
  [幅の検査](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/width.rs)も、
  提供側が空ならタプル要素の証拠を伝播せず、積がなければ積の入力を探す走査を省く。
  前者は辺数に比例する保存領域、後者は該当しないグラフ全体をたどる費用を省く。
  核での関連箇所は [SequenceSupport](../../../lean/Yulang/SequenceSupport.lean) と
  [Exposure](../../../lean/Yulang/Exposure.lean)。
- [モジュールの解決](../../../crates/yu-core/src/effect/nominal/syntax/modules.rs)では、
  無修飾の型注釈の名前が候補から確実に外れる場合だけ、その位置のカーソルを作らない。
  構築子、別名、参照、複数の一括導入による曖昧な名前を含める。修飾パスと catch 節は
  従来の解決に渡し、外側の注釈を飛ばしても子の走査は続ける。最悪時の走査量は変わらない。
- [共有表](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/checkpoint/bundled/image/workers.rs)
  の登録条件は、ネイティブの型検査がスレッド内で標準ライブラリの解を再利用し、
  利用側も成功したことである。配布用の埋め込み記録を優先し、共有するのは初期化前の
  標準関数だけに限る。入力の初期化や以降の再試行を省かない。共有できた場合は標準関数の
  制約を改めて解く代わりに、記録を復号し、構文位置と弱参照を現在の環境に結び直す。
  環境の照合中はロックを保持し、復号前に離す。復元できない場合は通常の検査に戻る。
  保持するキーと本体は標準環境あたり 2 件、各 4 MiB 以下。この制限は符号化中の一時領域や
  読み手の参照に及ばない。登録を試みたスレッド内の同じ記録について、上限超過や追い出しの後に再登録しない。
- compact は[位置の保存](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/checkpoint/bundled/image/sites.rs)
  の際に、根からの読み直しを省く。Rowan 0.15.17 で空でない区間を含む子は各祖先で一意なので、
  同じ区間かつ同じ種類の祖先があれば復号が手前で止まり、それ以外は元の節点まで届く。
  空区間では従来の照合を残した。デバッグビルドでは空でない位置も従来の復号結果と突き合わせる。

[推論費用の設計](../../design/2026-12-22-inference-cost.md)と
[ModuleInterfaceCache](../../../lean/Yulang/ModuleInterfaceCache.lean) を参照。
`CheckedPrefix.Bundled` の `embedded_exact` は読んだ解が成功した検査の射影であるという
前提を置く。`Bounded.promote_valid` も妥当な項目を加える場合の補題である。
今回の Rust 実装が前提を満たすことや、並行実行の正しさを証明したものではない。

## 計測と再現

WSL2、Linux x86_64、Core i7-12700、Rust 1.100.1、mimalloc。通常の
`cargo build --locked --release -p yu-core --lib --features syntax` を使用した。
`YUAMI_STANDARD_HEADERS` は未設定、`YUAMI_CACHE=off YULANG_CACHE=off`。
ファイルの読み込み、標準環境の取得、スレッドの作成・終了を除き、構文解析とリンク、
型推論、結果の破棄を含む `Prelude::check_at` の区間を `Instant` と
`CLOCK_THREAD_CPUTIME_ID` で測った。

入力本体は順に 522、778、1,264 バイトである。主な仕事は導入された標準ライブラリの検査にある。
[43 入力](../2027-01-01-inference-cold/paths.sh)は examples 26 例、tools の 4 例、
生成 13 例。時間は[元の計測器](../2026-12-31-main-inference/probe.rs)の 20 組ごとに
反復数で割ってから合計した。small、wide、weak、fields は 43 入力に含めない。
両プロセスを CPU 10 に固定し、先に測る版を交互に変えた。前回のばらつきを考慮し、
[2 区間](prepair.py)とも予熱 1 組と本測定 5 組を同一のプロセス対で実行した。

[基準版のプロファイル](profile.txt)は共有前の 3 例で 2,123 サンプル。コールグラフの取得は
権限不足で 2 回失敗した。ユーザー空間のシンボル別の自己費用を 0.35% 以上に絞り、
長い行は短くした。割り当て、Rowan カーソルの操作、形の展開に分散していた。
このため、各操作を減らす変更と、同じ標準関数群を解き直さずに済む変更を合わせて調べた。
[実行時間](times.txt)は失敗 2 回を含むプロファイル 3 回、割り当て 3 回、
時間比較 2 プロセスの計 8 起動、経過時間の合計は 66.571 秒。ビルド、差分照合、テストは含まない。

リポジトリのルートから、保存した結果の再集計と[比較の再現](reproduce.sh)を行える。
再実行には main の履歴と利用可能な CPU 番号が必要。`PROFILE=1` は perf を使える場合に限る。

```bash
Z=notes/verification/2027-01-01-inference-entry
python3 -B "$Z/stats.py" "$Z"
python3 -B notes/verification/2027-01-01-inference-reuse/summary.py "$Z/final.jsonl"
PROFILE=1 CPU=10 bash "$Z/reproduce.sh"
```

## 照合と検査

control と final の間で `--check` 43 入力、`--public` 50 入力が一致した。
さらに[既存の集合](differential.txt) 11,003 件、[カーソル](cursors.txt) 395 件、
[位置](sites.txt) 314 件、[オペランド](operands.txt) 474 件、[注釈](annotations.txt) 1 件の
計 12,187 件で `--report` の出力をバイト単位で比較した。受理・拒否、診断の位置、警告、
公開型、Script と CPS それぞれの実行記録に変更前後の差はなかった。
これは両実行系の一致を意味しない。既存の receiver0647.yu では両版とも Script は
`1\n` を出力して成功し、CPS は同じ出力の後に `Err(Invalid)` となる。CPS の対象外も含む。
[入れ子の注釈](nested.yu)は `target` の曖昧さを 136..142 に報告し、
[回帰テスト](../../../crates/yu-core/tests/script_modules/annotations.rs)にも加えた。

公開用の作業ツリーでは下記の検査を実施した。
`::syntax::` は位置の変更前後とも 1,180 件成功、18 件無視。27 本の統合テストで 2,359 件成功、1 件無視、
cli_cps の linked が 27 件、script_stats の指定範囲が 14 件成功した。
compact の後には位置の新旧照合を有効にして、共有表と埋め込み記録の検査 8 件も通った。
[新規スレッドでの実例](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/checkpoint/bundled/image/workers.rs)
では順に 1,818、1,818、691 件の見出しを復元し、警告と公開型の一致を検査した。
利用側が失敗したときの診断、成功時だけの登録、異なる導入環境での不使用も検査した。
compact での生成例の全件再照合、ワークスペース全体のテスト、埋め込み配布物の作成、
Wasm での実行、Lean のビルドと公理監査は行っていない。

```bash
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace -j5
cargo check --locked -p yu-core --lib --target wasm32-unknown-unknown --features syntax -j5
cargo test --locked -j4 --lib -p yu-core --features syntax -- ::syntax:: --test-threads=4
cargo test --locked -j4 --features syntax -p yu-core --no-fail-fast \
  --test script_modules --test script_aliases --test script_lists --test script_arrays \
  --test script_rows --test script_methods --test script_weak --test script_poly \
  --test script_reference_annotations --test script_shape_diagnostics \
  --test script_bind --test script_order --test script_patterns --test script_apply \
  --test script_choice --test script_handlers --test script_incremental --test script_casts \
  --test cli_realms --test role_demand --test role_receiver_patterns --test union_roles \
  --test script_rule --test formal_scalar_choices --test written_product_formals \
  --test reference_member_selection --test attached_impl -- --test-threads=3
cargo test --locked -j4 --features syntax -p yu-core --test cli_cps -- linked:: --test-threads=2
cargo test --locked -j4 --features syntax -p yu-core --test script_stats -- stationarity:: regression:: bioc::truncated_pca --test-threads=2
cargo fmt --check
timeout 780s cargo test --locked -j4 -p yu-core --lib --features syntax -- ::rows::checkpoint::bundled::image:: --include-ignored --skip prechecked_distribution_reads_real_clients_from_an_empty_cache --test-threads=2 --nocapture
cargo check --locked --workspace -j4
cargo test --locked -j4 --lib -p yu-core --features syntax -- ::syntax:: --test-threads=4
```
