# 効果の送信頻度と配列の版の検査条件

[結果](README.md)・[計画](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#状態を持たないハンドラと単位値の要求)

## 再現

履歴のあるチェックアウトで未作成の出力先と論理 CPU を指定する。
Linux、Rust と C のコンパイラ、Python 3、Node.js、GNU time、taskset、
Valgrind と callgrind_annotate を使用。Lean の検査は独立して行う。

```bash
bash notes/verification/2026-12-31-dense-requests/replay.sh /tmp/yuami-dense 6
cd lean
lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-dense-requests/Dense.lean
```

[再現スクリプト](replay.sh)は旧版 1d97ec3dfe、中間版 6030a48ee3、
変更版 f3656ae9ed の順に、旧版に対象ファイルを重ねてビルドする。
出力には結果とログを残し、一時ディレクトリを終了時に削除する。
今回の計測では既存のビルド先を使い、各工程を個別に実行した。
まとめたスクリプトは構文、入力生成と重ねるファイルの内容までを照合し、
空のビルド先からの通し実行は行っていない。

WSL2 Linux x86-64、Core i7-12700、論理 CPU 6、Rust 1.100.1、
Python 3.14.4、Node.js 26.14.0、Valgrind 3.26.0。別のビルドも並行した。
表の base と jit はいずれも JIT 有効。ディスクキャッシュは無効。
計時用には mimalloc をリンクした。測定したライブラリのビルドは次のとおり。

```bash
cargo build --release --offline --locked -p yu-core -j5 --features syntax,pdf,jit --lib
```

## 入力と時間

[測定](measure.sh)は[前回の比較手順](../2026-12-31-resumed-loops/protocol.md)を使用。
起動、解析、ソースのコンパイルを除く。VM 作成、実行中の機械語生成、
出力の文字列化とバッファへの書き込みを含め、毎回答えを照合する。

- [初回](../2026-12-31-first-traversal/cold.py)は新しいプログラムとスレッドで
  各 7 回交互に実行し、3 セッション。速度比はセッションごとの中央値の比の中央値。
- [予熱後](../2026-12-31-recursive-code/measure.py)は 16 回予熱後、
  16 回ずつ 6 組、3 セッション。4 回ごとに実行器を切り替える。
  各組、各セッションの順に中央値を取り、速度比は 3 セッションの中央値同士の比。
  total は予熱を含む。初回・予熱後とも比の範囲は 3 セッションの最小と最大。
- [送信頻度と複数回の再開](../2026-12-31-resumed-loops/branches.py)は
  2,048 反復、1,024 要素。各反復で配列の先頭に 1 を足して途中の版を束縛し、
  さらに 2 を足す。every は指定周期で送り 10 を受け取り、途中の版の先頭と足す。
  twice は指定位置で 10 と 20 で再開し、split は 2 か所でそれぞれ 2 回再開する。
- [追加の 10 本](dense.py)は周期判定を省いた 8 通りと fold、double。
  unit は単位値を受けて 10、int は添字を受けて添字 + 10 を返す。
  State は要求回数を運び、最後に結果に足す。Only では状態引数を持たない。
  Word は途中で先頭の値だけを束縛し、Saved は途中の版から後で読む。
  fold は添字と応答 10 を足し込む。double の応答はそれまでの要求回数で、
  一周 2 回ずつ応答を加算し最後に要求回数を足す。
- [他言語](peers.sh)は[同じドライバ](../2026-12-31-ordered-stores/peers.py)で
  予熱後と同じ回数。[Node](peer.mjs) と [Python](peer.py) は配列の初期化、
  通常の関数による応答、答えの文字列化と改行を含む。整数表現は各言語に従う。
  Node の最適化完了時点は特定していない。
- 既存の[送信 5 本](effects.txt)、[配列・探索 26 本の初回](cold.txt)と
  [予熱後](warm.txt)、[日常例 16 本](daily.txt)を併測した。

[中間版](initial/meter.tsv)と[追試](initial/second/meter.tsv)、
[変更版](meter.tsv)と[追試](second/meter.tsv)の計 34 組。追試では 26 本の
初回だけを省いた。各組は計時ドライバ 1 個と実行器 2 個 × 3 セッション。
計時 238 プロセス、実時間合計 44.51 秒。ビルド、検算、集計、確保要求と
Callgrind の調査は計時に含めていない。

## 時間と独立の照合

[初回の命令数](../2026-12-31-resumed-loops/profile.sh)は count::measured、
[短い例](short.sh)は各 17 回目の Program::run_with_args を Callgrind で集計。
各列は呼び出し先を含み、インライン化の影響を受ける。列の合計は総数にならない。
短い例の実行器が出力する経過時間は使わない。
[確保要求](../2026-12-31-node-storage/alloc.rs)は予熱を除いた初回の System への要求。
再確保は件数に含み、bytes は再確保後のサイズを足した累計、peak は生存量の最大増分。
[SSA の計数](../2026-12-31-loop-handoff/steps.rs)は 16 回予熱後の別実行を使う。
[再開数等の表](../2026-12-31-resumed-loops/resumed.rs)では native と resumed は
local の内数。requests は観測実行で記録した。

[配列の版の検査](versions.py)は 2 本の配列、条件付きの書き換えを含む 131 反復。
保存する位置 3 通り、読む添字 2 通り、送信周期 3 通り、整数の初期値 2 通りの
[全 36 件](reads.tsv)で Python の答えと[スクリプト、通常、観測](../2026-12-30-indexed-sums/check.rs)
の結果を照合した。大きい初期値は小整数の範囲を越える。
既存の範囲 44 件、版 84 件、途中の値 132 件、再開 360 件、答え 26 件、
深さ 311 件、送信 6 件、分岐 8 件の表も再生成し、以前の記録と一致した。

## 実装の検査

```bash
cargo test --offline --locked -j5 -p yu-core --features syntax,pdf,jit --test cps_runtime -- ssa::dense ssa::plans::the_same_fold --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf --test cps_runtime -- ssa:: local_loops:: --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j3
cargo check --offline --locked -j3 -p yu-playground --target wasm32-unknown-unknown
```

集中 9 件、ライブラリの対象 313 件、JIT 有効の 805 + 11 + 18 + 30 件、
JIT なしの対象 181 件が成功。計時に使った release ライブラリでも
[実行テスト](../2026-12-31-series-folds/release.sh) 805 件が成功。
整形、依存グラフ、ワークスペース、Wasm の検査も成功した。組版の Priced、
letter に既存の未使用警告がある。全ワークスペースの全テストは未検査。

[Lean の補題](Dense.lean)は上記の検査で eraseUnit は依存公理なし、
saved は propext。同一のステップを仮定した状態と回数の一致、および書き込んだ版での
同一添字の読み取りを扱う。Rust の変換全体の正しさは証明していない。

## Wasm での出力の照合

cb85de2bc0 で追加の照合を行った。wasm32-unknown-unknown、wasm-bindgen-cli
0.2.130、Node.js 26.14.0 を使用。新しい出力先を指定すると、その下に専用の
ビルド先を作る。第 2 引数には既存の専用ビルド先を指定できる。

```bash
bash notes/verification/2026-12-31-dense-requests/wasm.sh /tmp/yuami-dense-play
```

[入力生成とビルド](wasm.sh)では 13 本の要求、複数回再開する 5 本、
配列の版 36 本を準備する。[レジスタ実行](wasm.rs)の初回と 2 回目の結果、
[Playground](play.cjs) の run と rerun を各入力の期待値と照合した。
54 本すべてで出力が一致し、最初の組の 13 本はそれぞれ両回とも SSA が
2,048 反復を実行した。SSA の機械語での反復数は 0。ビルドと検査を個別に行った後、
同じ Cargo ビルド先を使ってスクリプトを実行し、入力と結果の一致を確かめた。
ブラウザ UI と Wasm での実行時間は調べていない。
