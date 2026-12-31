# 中断後の反復の検査条件

[結果](README.md)・[計画](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#中断した反復の正常終了)

## 実行

履歴のあるチェックアウトで、未作成の出力先と論理 CPU を指定する。
Linux、Rust と C のコンパイラ、Python 3、Node.js、GNU time、taskset が必要。
[再現スクリプト](replay.sh)は一時ディレクトリを終了時に削除し、結果とログを残す。

```bash
bash notes/verification/2026-12-31-resumed-loops/replay.sh /tmp/yuami-resumed 6
cd lean
lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-resumed-loops/Resume.lean
```

WSL2 Linux x86-64、Core i7-12700 の論理 CPU 6、Rust 1.100.1、Python 3.14.4、
Node.js 26.14.0。基準は 4dbfb9630f。中間版は空振り 1 回で打ち切る変更、
最終版は空振りを連続 8 回まで許す変更。どちらも基準に当該ファイルだけを重ねる。
取り込み時の別件の更新を計測に含めない。ビルド中の別プロセスもあるため
小差からは判断しない。旧版と変更版の両方が JIT 有効で、表では base と jit。
計測には次のビルドのライブラリを使った。

```bash
cargo build --release --offline --locked -p yu-core -j5 --features syntax,pdf,jit --lib
```

## 同じ入力での比較

[測定](measure.sh)では起動、構文解析、コンパイルを除き、VM 作成から答えの
文字列化と出力バッファへの書き込みまでを含める。ディスクキャッシュは無効。
時間を測る Yuami の実行器には mimalloc をリンク。毎回回答を照合する。

- [初回](../2026-12-31-first-traversal/cold.py)は新しいプログラムとスレッドで
  交互に各 7 回を 3 セッション。速度比はセッションごとの中央値の比の中央値。
- [予熱後](../2026-12-31-recursive-code/measure.py)は 16 回予熱後、
  16 回ずつ 6 組、3 セッション。4 回ごとに処理系を切り替える。各組の中央値から
  セッションの中央値を求める。速度比は 3 セッションの中央値同士の比。
  時間の合計を使う列は予熱を含む。初回も予熱後も速度比の範囲は 3 セッションの最小・最大。
- [送信位置の変更](branches.py)は 2,048 反復、1,024 要素の配列。各反復で
  先頭の値に 1 を足し、途中の版を保存してさらに 2 を足す。twice は添字が指定値の
  ときに送信し、10 と 20 で同じ継続を再開。それぞれの応答に途中の値を足して
  記録する。split は添字 2 と指定値の 2 回送信し、各枝で記録を加算する。
  every は添字が指定周期の倍数なら送信して 10 で 1 回だけ再開する。
- [他言語比較の実行器](prepare.sh)は[前回](../2026-12-31-ordered-stores/peers.py)の
  計時と集計を使用。[Python](branches_peer.py) と [Node](branches.mjs) には
  分岐ごとに残りを呼ぶ手続きを書いた。1 本目の枝は配列をコピーし、2 本目は
  元の配列を引き取る。途中の版からは使用する 1 要素だけを退避する。各回に
  配列の初期化・答えの文字列化・改行を含め、予熱後の回数は上記と同じ。
  結果を得る時間の比較であり、言語機能としての継続の実装は異なる。
- [既存の例](../2026-12-31-ordered-stores/protocol.md)も同じ設定で比較。
  一度だけ再開する整数送信を含む 5 本、配列や探索 26 本、日常例 16 本を使う。

## 時間と独立の照合

[反復数の集計](resumed.rs)は通常実行の計数を記録する。local の内数が
resumed と native であり、両者には重なりがある。trace_local と requests は
観測実行での値。観測実行では再開後の反復を元の命令列で処理する。
[検算](shots.py)では送信とループ制御の位置を動かし、独立した Python 計算と
[スクリプト・通常・観測の 3 経路](../2026-12-30-indexed-sums/check.rs)を比較する。

## 検証記録

中間版 1e07434ee5、最終版 a9b8b9c947 の計測対象の Rust ファイルは、
それぞれ計測時の ed4eee6c6d、fbcda0b3f3 と内容が一致する。前者 2 件は
18d9645b0c へ載せ直した後の履歴。計時は[中間版](initial/meter.tsv)、
[最終版](meter.tsv)、[追試](second/meter.tsv)を合わせて 15 組。
各組は計時ドライバ 1 個と実行器 2 個 × 3 セッション。計 105 プロセス、
実時間合計 26.84 秒。ビルド、検算、集計、命令数と確保要求の調査を除く。

[命令数](profile.sh)は Valgrind の Callgrind による初回 1 実行の値。
first_run は測定対象の関数を含む総数。各関数の列は実行器の該当シンボルに
帰属した呼び出し先を含む数であり、インライン化された処理は独立に数えられない。
列を合計して全体の費用を求めることはできない。確保要求は
[前回と同じ方法](../2026-12-31-ordered-stores/protocol.md)で調べた。

```bash
cargo test --offline --locked -j5 -p yu-core --features syntax,pdf,jit --test cps_runtime -- local_loops::resumed local_loops::ordered --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf --test cps_runtime -- ssa:: local_loops:: --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j3
cargo check --offline --locked -j3 -p yu-playground --target wasm32-unknown-unknown
```

集中 15 件、ライブラリの対象 313 件、JIT 有効で 796 + 11 + 18 + 30 件、
JIT なしの対象 172 件が成功。比較した release ライブラリでも
[実行テスト](../2026-12-31-series-folds/release.sh) 796 件が成功した。
既存の範囲 44 件、版 84 件、途中の値 132 件、結果 26 件、深さ 311 件、
送信 6 件の表は再生成して前回の記録と一致。載せ直した後、JIT 有効の
4 スイートを -j4、3 スレッドで再実行し、同数が成功。整形、依存グラフ、
ワークスペースと Wasm の検査も再実行して成功。Wasm では組版の Priced と
letter に未使用警告が出た。Wasm の実行時間、全ワークスペースの全テストは未検査。

[Lean の補題](Resume.lean)は上記コマンドで検査し、shots の依存公理は
Quot.sound、cursor は propext と Quot.sound。Rust の実装と核との
対応全体を証明したものではない。
