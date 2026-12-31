# 計測条件と検査

[結果](README.md)・[計画](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#初回の走査)

## 再現

履歴を含むチェックアウトで、未使用のディレクトリと空いている論理 CPU を指定する。
Linux、Rust、Python 3、OCaml のネイティブコンパイラを使う。

```bash
bash notes/verification/2026-12-31-first-traversal/replay.sh /tmp/yuami-rows 6
```

[再現スクリプト](replay.sh) は旧版 `a71e2b8503` の `script/cps` に計測した
新版の Git の木 `31511aacc7` を重ねる。旧版では[前回](../2026-12-31-pair-traversals/protocol.md)
の最終 release ライブラリを再利用した。実装と依存は同じで、前回のビルド後に入った
変更はテストと記録だけ。計測器の `base` と `jit` は変更前後を表し、両方で JIT が有効。

WSL2 Linux x86-64、Core i7-12700 論理 CPU 6、Rust 1.100.1、Python 3.14.4、
OCaml 4.14.2。`cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib`。
他の作業とビルドが並行していた。実時間の計測には mimalloc を使用。
[計測スクリプト](measure.sh)では同じ論理 CPU に固定して処理系ごとに別プロセスを起動し、
同じ入力で順を入れ替えて比較した。入力の列は実行ごとに新しく作る。
Yuami の計測には VM の作成、実行からバッファへの出力、VM の解放を含む。
起動、ソースの読み込み、型検査、レジスタ命令への変換は除く。

### 先行入力の影響を除いた初回

[専用ドライバ](cold.rs)は毎回新しいスレッドを作り、その中でプログラムを新しく作る。
スレッド作成とプログラムのコンパイルは計時外。SSA の計画と生成済みの機械語を
前の入力から引き継がない。[12 本](../2026-12-31-pair-traversals/prepare.py)は
4,096 組で、各行が `((i*233) mod 1021, i+1)`。予熱はしない。
[比較](cold.py)は各 7 回、順序を交替して 3 セッション。
セッションごとに実行時間の中央値と旧版÷新版を取り、その中央値と倍率の範囲を示す。
[各回](cold.csv)には実時間とプロセス CPU 時間を収録した。期待値を毎回照合し、
全計時の後にもう一度新しいスレッドで初回だけを実行し、SSA の機械語生成・再利用・
機械語での処理件数がすべてゼロであることを検査する。OS のページキャッシュや
プロセス内のアロケータの状態は初期化していない。

### 繰り返し使う場合

[前回と同じドライバ](../2026-12-30-map-and-text/driver.rs)でレジスタ命令を引き継ぐ。
4 回ずつ交互に実行し、16 回の予熱後、16 回ずつ 6 組を測る。組内の中央値、
組間の中央値の順に取り、新しいプロセスで 3 セッション繰り返す。
[OCaml List との比較](../2026-12-31-pair-traversals/compare.py)は
[List.init で毎回列を作り直す](../2026-12-31-pair-traversals/peer.ml)。
OCaml は出力の文字列化を除く。[各組](warm.csv)の first は同じプロセスで
前に実行した例から機械語を再利用できるため、上記の独立した初回と区別する。

[保持と再利用の 8 本](rows.py)は 4,096 組の `(i,i+1)` から始める。
retain は 1 要素のリスト、triple は 3 項の組、record は組を含むリストと整数のレコード、
many は 4 組をまとめたリスト。取り出す位置は先頭、中央、末尾。
record_fold はレコードに変換した全行で集計する。nested は入れ子の結果から両端を
2 回落とした後に変換し、全件を集計する。boxed は行ごとに長さが変わる例で、
nonlinear はさらに二次式の列を作る。
[追加の 6 本](../2026-12-31-pair-traversals/paths.py)と同じ
[計測器](../2026-12-30-map-and-text/paired.py)を使い、集計では新版÷旧版を示す。
[日常例 16 本](../2026-12-31-recursive-code/measure.py)の倍率は旧版÷新版。

[確保の集計](../2026-12-31-node-storage/alloc.rs)はシステムアロケータで 16 回予熱後の
1 回を数える。再確保は新しいサイズで 1 回計上する。ピークは計測開始時点に対する
生存バイトの増分。機械語の領域、スタックなどは含まない。
[各実行経路の反復数](../2026-12-31-pair-traversals/steps.rs)も計時と別に取得する。

## 正しさ

[通常、観測、Script の出力比較](../2026-12-30-indexed-sums/check.rs)を 12 本、
17 組の縮小版 12 本、効果と添字など 6 本、[保持の 8 本](answers.tsv)に適用する。
さらに新版で縮小版以外の 12 本と保持の 8 本を[深さの上限 12 通り](../2026-12-30-everyday-integration/depth.rs)
で実行し、通常と観測の[成否](depth.tsv)と答えを照合する。
[組](../../../crates/yu-core/tests/cps_runtime/ssa/pairs.rs)の 131 件の保持例は結果を維持し、
経路の期待を通常実行から SSA に変更した。従来の再利用条件を検査するため、17 件で
通常実行になる例も残した。[行](../../../crates/yu-core/tests/cps_runtime/ssa/rows.rs)で
レコードのキーの順序、型変換、更新前の値、幅、桁あふれ、再開しない枝を調べる。

範囲をそのまま返す式 `xs.map: \(x,y) -> (x,(0..<2))` は旧版の
`compile_cps_at` で `Unsupported(ColonApplicationTail)` になり、実行結果を比較できなかった。
ループの展開用に持つ範囲は、戻り値としてリストを格納する変換から除外した。
範囲を内部で畳み込んで整数の組を返す場合を実行テストに含めた。

[Affine.lean](Affine.lean) の fitsAt と [Rows.lean](Rows.lean) の length、roundtrip は
`propext`、exactAt は `propext` と `Quot.sound` に依存する。数学上の範囲と語の順序を扱い、
SSA と Rust との対応や生成した機械語の安全性は対象外。

```bash
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-first-traversal/Affine.lean)
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-first-traversal/Rows.lean)
cargo test --offline --locked -j1 -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j1 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo test --offline --locked -j1 -p yu-core --features syntax,pdf --lib -- 'machine::rebuild::' 'machine::ordered::' 'machine::walk::' 'program::value::node::' 'value::packed::' --test-threads=2
cargo test --offline --locked -j1 -p yu-core --features syntax,pdf --test cps_runtime -- ssa::pairs:: --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j1
```

JIT 有効時は単体テスト 287 件、実行系 727 件、関連の 11、18、30 件が通った。
JIT 無効時は単体テスト 55 件と組に関する 18 件が通った。計測した release ライブラリに
[直接リンク](../2026-12-31-jit-creation/release.sh)した実行系の 727 件も通った。
両版とも 38 本の 3 経路で出力が一致した。深さを変えた 240 通りでは
成功 220 件とエラー 20 件で通常と観測の結果が一致した。
全機能のテストと Lean プロジェクト全体の検査は行っていない。

## 計測の範囲と追加調査

初回の比較で、従来から機械語で実行できた処理が予熱後にやや遅くなったため、
確保の集計を除いて同じ CPU と同じ実行ファイルで全組を再計測した。
[最初の比較](meter.tsv)、[追試](recheck/meter.tsv)とも cold、rows、paths、daily が
各 6、warm が各 9 プロセスで、確保を測った 2 版を加えて計時対象は 68 プロセス。
比較スクリプトと確保の集計の実時間は計 53.02 秒。コンパイルと計時しない照合は別。

追加の切り分けでは、計時に使ったライブラリにリンクした
[反復数の計測器](../2026-12-31-pair-traversals/steps.rs)を GDB から実行した。
入力は標準の 12 本をファイル名順に並べ、最後に nonlinear を追加した。
このビルドの x86-64 では、両版で `JITModule::get_finalized_function` の先頭から
105 バイト先の `ret` で、戻り値レジスタ RAX が機械語の先頭を指す。
停止ごとにその位置から 512 バイトを採取したところ、全 373 回、16 種類の列が
順序を含めて一致した。各列の末尾のゼロを除いた長さは最大 248 バイト。
機械語の入口付近の比較であり、実行ファイル内の VM の命令、呼び出しの前後の費用、
コード配置の影響は切り分けていない。オフセットはビルドに依存する。
