# 継続の使用回数で計算と効果をまとめる実験

[設計](../../design/2026-12-30-continuation-arguments.md) の試作を Cargo の `ssa` で有効にした。
一つの要求から生じた継続を、通る枝ごとに一度だけ使う場合を検出する。要求元で進める計算と、
応答・ハンドラの次状態を同じ値の列に落とす。通常の評価と機械語生成はこの列を共有する。
対象に入ると各要求での捕捉・再設置が消え、反復数に対して線形の計算が残る。
変換の上限は 512 操作、384 定義。未対応の区間でも入口でこの範囲の解析と一時領域の費用がかかりうる。

## 65,536 反復

[7 例の生成と Python による検算](cases.py) を使った。単位は ms。各処理系 6 組の中央値。
`base` と `plain` は機械語生成なし、`before` と `jit` は機械語生成あり。
`plain` と `jit` は今回の実験が有効。[全入力の中央値・範囲・初回・実行回数](paired.txt)、
[生値](paired.csv) を併記する。

| 例 | 意味 | base | plain | before | jit | 要求数 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| variable | 引数を含む組と短絡 | 111.560 | 6.986 | 103.840 | 1.144 | 0 |
| computed | 反復ごとに組の値を計算 | 90.265 | 4.806 | 89.130 | 1.330 | 0 |
| emit | 一つ目は条件付き、二つ目は毎回要求 | 27.599 | 2.088 | 28.209 | 0.707 | 68,536 |
| branch | ハンドラの両方の枝で末尾再開 | 45.303 | 2.302 | 43.939 | 0.605 | 65,536 |
| reply | 旧状態から整数を返し、要求元も更新 | 30.071 | 1.968 | 31.985 | 0.639 | 65,536 |
| mod | 5 回のうち 2 回で剰余を使って状態更新 | 18.830 | 2.219 | 19.003 | 1.053 | 26,215 |
| mixed | 内側リスト・分岐・整数応答・局所状態 | 182.425 | 4.618 | 196.223 | 1.153 | 131,072 |

`mixed` は変換実装の後に組み合わせた例。すべての評価で答えは `-187084562560094`。
機械語生成なしで 39.5 倍（159.59～198.58 → 3.64～5.56 ms）、ありで 170.2 倍
（154.26～200.52 → 0.69～1.21 ms）。実験有効時の初回はそれぞれ 4.58、1.66 ms。
旧版が個別の要求を処理していた例での差である。既存の専用経路で速かったプログラムや、
捕まえた継続を保存して後で呼ぶ場合に一般化できない。

`mixed` の 2,048 反復でも 6.156 → 0.188 ms、JIT 有効で 6.403 → 0.175 ms。
この大きさはどちらも定義列を直接評価する。32 反復は全例が変換の下限未満で、
`mixed` は 0.097 → 0.096 ms、JIT 有効で 0.096 → 0.091 ms。
短い反復では `emit` のように 0.018 → 0.024 ms と逆向きの変動もあった。
速さの倍率から計算量の次数が変わったとは判断しない。

[計時器](bench.rs) は起動、入力の読み込み、標準環境の初期化を除外し、
`compile_cps_program_at` を別に計時する。21 入力のコンパイル時間の中央値をさらに
中央値でまとめると base 3.70、plain 4.33、before 4.11、jit 3.61 ms。
通常版と JIT 有効版で方向が異なる。コンパイルの短縮を示す結果は得られていない。
各実行では新しい VM で計画を作り、長い場合の機械語生成も毎回含む。実行結果は 6 回とも照合。
別の実行で `evaluate_ssa` から反復数、要求数、機械語で進めた反復数、算術失敗による破棄回数を取る。
`ssa_rollbacks` が数えるのは評価中の失敗で、変換の辞退や最後の公開条件の不成立は含まない。
旧版の計数欄は便宜上 0 とした。

## 同じ整数計算を直接書いた場合

[Node](rivals.js) と [Python](rivals.py) は同じ順で計算し、ハンドラの状態を変数として持つ。
継続を実装する費用は負わない。65,536 反復で、すべての整数が JavaScript でも正確に表せる範囲。
[短い予熱の比較](rivals.txt) で Node の `branch` が 0.136～2.179 ms に振れたため、
両方の JIT を長く予熱して交互に測り直した。右二列は 8 組、予熱 48 回、本測定 24 回の
プロセスごとの中央値の中央値と最小～最大。Yuami はここでも各回の機械語生成を含む。

| 例 | Python 予熱 2 回 | Node 予熱 2 回 | Node 予熱 48 回 | Yuami jit 予熱 48 回 |
| --- | ---: | ---: | ---: | ---: |
| branch | 6.043 | 0.748 | 0.119 (0.070～0.717) | 0.677 (0.611～0.722) |
| computed | 30.416 | 4.614 | 3.988 (3.730～4.719) | 1.321 (1.166～1.592) |
| mixed | 19.534 | 1.130 | 0.714 (0.663～1.073) | 1.093 (1.048～1.187) |

`computed` は Yuami の中央値が約 3 分の 1。`mixed` は Node の約 1.53 倍の時間がかかり、
`branch` の差はさらに大きい。機械語を再利用した場合の時間は未測定。
[短い予熱の生値](rivals.csv)、[長い予熱の比較](sustained.txt) と [生値](sustained.csv)。

## 日常例の範囲

[従来の 17 本と反復の変形 12 本](daily.txt) を [同じ計時器](../2026-12-30-everyday/daily.py)
で比較した。[生値](daily.csv) に入力のハッシュも収録。Python と共通の 16 本の時間比の幾何平均は
通常版 0.402 → 0.438、JIT 有効版 0.357 → 0.344。Node と共通の 15 本では
0.825 → 0.892、0.718 → 0.689。外部の測定に由来する入力を含み、他のビルドと並行して実行した。

[別に 1 回の呼び出しを抽出](coverage.rs) し、計時用の取り込みと時計を除いた。
[16 本は新経路の反復数が 0](coverage-plain.tsv)。物理の例は残った取り込みがレジスタ版の
対象外だった。新経路が動かなかった例でも入口の検査費やコード配置は変わりうる。

短い測定で通常版の `concat` は 0.930 → 1.339 ms。そこで物理を除く 16 本を 8 組、
各 48 回予熱、24 回本測定で [追試](controls.txt) した。元の取り込みを保ち、
CLI と同じ選択で毎回新しい VM を起動した。`concat` は 1.003 → 0.903 ms と方向が変わった。
16 本の新旧時間比の幾何平均は通常版で実時間 0.864、プロセス CPU 時間 0.864、
JIT 有効版で実時間 1.029、CPU 時間 1.030。[生値](controls.csv) を見ると同じ処理でも
プロセス間で差が大きい。日常例全体への高速化は確認できていない。

[Callgrind の命令数](instructions.tsv) では、`bytes`、`concat`、`bfs`、`log` の
新旧差は通常版・JIT 有効版とも絶対値で 1.2% 以内。`mixed` の 2,048 反復は
通常版 37,843,626 → 1,590,833、JIT 有効版 37,829,740 → 1,693,740 命令だった。
[同じ入力を 2 回実行し、2 回目だけを集計](../2026-12-30-architecture-trials/count.rs) した。
この大きさでは新経路で機械語を生成しない。命令数の比較だけから実時間の悪化を否定はできない。

専用経路が先に選ばれる場合を含め、日常例ではこの試作で速く動く範囲がまだ狭い。
`ssa` は既定で無効とする。範囲を広げるには、取り込みや配列アクセスを含む日常例での適用と、
短い反復での変換費用、同じ区間に何度も入る場合のコード生成費用を調べる必要がある。

## 条件と再現

- Linux x86-64、WSL2、Core i7-12700。時刻の比較は CPU 6 固定。rustc 1.100.1、
  Python 3.14.4、Node v26.14.0、Valgrind 3.26.0。Cargo release、`syntax,pdf` に
  `ssa` と `jit` の有無を組み合わせた。キャッシュは無効。
- 計測元は `a5b95e39a8`。同じソースに `ca0a656955` の処理系だけの差分を適用したものを比較先とした。
  [再現手順](replay.sh) で展開する `crates/yu-core/src` と Cargo.toml は計測に使ったものと照合した。
  同時進行の型推論・エディタ等の変更を含む先端への載せ直し後にテストした。掲載した実時間は載せ直し前。
- [対比較](compare.py) は 7 例 × 3 サイズ × 4 版 × 6 組で 504 起動。組ごとに順を反転し入力を並べ替えた。
  毎回予熱 2 回と本測定 4 回。初回の欄は予熱の 1 回目。集計はプロセス内中央値を取り、
  次にプロセス間の中央値、最小、最大を取った。日常例も 6 組で 618 起動。
  反復の変形 12 本はひとまとめに起動し各例で予熱 1 回、本測定 3 回。
- [他言語](rivals-run.py) 36 起動、[長い予熱](sustained.py) 48 起動、
  [追試](controls.py) 32 起動、[命令数](instructions.sh) 20 起動。
  追試を最初に開始した際は 2 本の実行後に 3 本目のリンク未完了で停止した。そのデータは除き、
  全リンク完了後に最初から測った。合計 1,260 起動、[計測コマンドの経過時間](meter.tsv) 302.13 秒。
  事前の検算、ビルド、テストは集計外。比較の判断と許可範囲は [計画](plan.md) に記載。
- リポジトリのルートで次を実行する。日常例は `V2` の `ev` と `lv`、プロセス CPU 時間の追試は
  `EVIDENCE` の `yuami.rs`、`timer.rs`、`build.sh` を追加で使う。これら外部入力がないときは
  該当の検査を省く。新しい 7 例、境界の 36 例、比較用の他言語実装は同梱した。

```bash
here=notes/verification/2026-12-30-ssa
V2="$HOME/.cache/yuami-bench-2026-12-30/v2" EVIDENCE="$HOME/yulang-evidence-20261230" \
    bash "$here/replay.sh" "$(mktemp -d)/out" 6
```

## 意味の照合

- [既存の入力](../2026-12-30-architecture-trials/inputs.sh) 311 例、
  7 例の 32・2,048 反復、[境界の組合せ](edges.py) 36 例、計 361 例。
  `base`、`plain`、`jit` で Script、レジスタの通常実行と観測実行の結果またはエラーを照合した。
  境界の 36 例は 63・64・129・1,024 反復で要求元と受け手の条件を変え、反復後も同じ操作を呼び、
  独立に計算した値と照合した。深さ制限 0～9、12、16 で通常実行と観測実行を比較し、
  4,332 件ずつ版間でも一致。65,536 反復の 7 例は `base` と `jit` で同様に 84 件ずつ一致した。
- [回帰テスト](../../../crates/yu-core/tests/cps_runtime/ssa.rs) 10 件では、片方の枝で
  再開を打ち切る場合と二度再開する場合を新経路から外すこと、複数回の応答後の桁あふれ、
  未選択の除算、分岐と小数、機械語経路などを確認した。既存の期待値は変更していない。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
  [CI](../../../.github/workflows/lean.yml) の `--run` 24 本を実行。追加 6 定理の
  依存は `propext`、定理によっては `Quot.sound`。成功する各一歩の対応は仮定であり、
  Rust の変換や機械語生成の証明は含まない。

再検査に使ったコマンドは次の通り。

```bash
cargo fmt --check
cargo xtask check-graph
cargo test --offline --locked -p yu-core --features syntax,pdf,ssa,jit --no-fail-fast --test cps_runtime --test script_arrays --test script_lists --test script_casts --test script_resumed_hygiene -- --test-threads=2
cargo test --offline --locked -p yu-core --features syntax,pdf,ssa,jit --lib -- linear::choice cps::program::image::tests cps::program::machine::transfer::tests --test-threads=2
cargo test --offline --locked -p yu-core --features syntax,pdf,ssa --test cps_runtime -- --test-threads=2
cargo test --offline --locked -p yu-core --features syntax,pdf --no-fail-fast --test cps_runtime --test script_lists --test script_arrays --test script_list_view --test script_list_ports --test script_reference_annotations --test script_handler_state --test script_casts --test script_nested_columns --test script_patterns --test script_resumed_hygiene --test cli_cps -- --test-threads=2
cargo check --workspace --offline --locked -j2
cargo check --offline --locked -p yu-core --no-default-features -j1
```

`ssa,jit` を併用した 5 対象 1,034 件と、分岐解析・保存形式・継続の単体テスト 12 件、
`ssa` のみを追加したレジスタ実行 648 件、両方を外した 12 対象 1,340 件（CLI 83 件を含む）が通過。
書式、依存グラフ、ワークスペース、最小構成も通過した。既存の `Priced` と `letter` の未使用警告あり。
検証は上記の対象に限り、全機能の組合せや Wasm 版の評価は行っていない。
