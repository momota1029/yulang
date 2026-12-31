# 再現方法と検証範囲

[計画](plan.md)・[結果](README.md)・[再現用スクリプト](replay.sh)

リポジトリのルートで未使用の出力先と使用可能な Linux の論理 CPU 番号を指定する。

```bash
bash notes/verification/2026-12-31-inner-loops/replay.sh /tmp/yuami-inner-results 6
```

旧版は `20fd16827a`。新版はそこに `7d47af51ba..47033cfa3b` の
`crates/yu-core/src` の変更を適用したもの。比較用の両版は同じ標準ライブラリを使う。
計測時のソースと再構成時のソース、入力ファイルの一致を調べた。
後から取り込んだ組版の変更は数値の比較に含めない。

## 条件

- WSL2、Linux x86-64、Core i7-12700 の CPU 6、Rust 1.100.1、Cranelift 0.135.11、
  Python 3.14.4、Node 26.14.0。別のビルドと並行。スタック上限 64 MiB。
- 新旧とも `cargo build --release --locked --offline -j4 -p yu-core --features syntax,pdf,jit --lib`。
  実測では専用の既存依存物を共有し、yu-core は各回クリーンビルドした。
  [ドライバ](../2026-12-30-map-and-text/driver.rs)にリンクする際、複数の構成があったため
  `MIMALLOC` で `libmimalloc-f291bfb0a7413c49.rlib` を指定した。再現手順では空のビルド先を使う。
- `YUAMI_CACHE=off YULANG_CACHE=off`。起動、Prelude、入力の検査・コンパイル、検算は計時外。
  計時区間は新しい VM での実行から出力の作成まで。機械語の生成を含む。
  同じ入力のコンパイル結果とスレッド内の機械語を引き継ぐ。
- [個別の比較](bench.py)は独立したプロセスを新旧 3 組、同じ CPU で交互に各 112 回。
  各組の最初の 16 回を予熱に使い、その後 16 回ずつ 6 組の中央値からセッションの中央値を取る。
  表は 3 セッションの中央値と最小・最大。初回と累積値は予熱を含む最初の実行から数える。
  入力順は 2 セッション目で反転。[全実行の値](bench.csv)は ns、[集計](bench.txt)は ms。
- [Python](peers.py) と [Node](peers.cjs) も各 3 プロセス。同じ入力と出力値で検算する。
  各関数内の反復を計時し、出力の整形は除外。最大公約数は同じ除算の反復で求める。
  Python の `math.gcd` は別に測る。バイト列は文字列の作成と符号化から含める。
  `give` の返信と状態更新は通常の変数で表した。汎用ハンドラを構築する処理は含まない。
- [日常例](../2026-12-31-recursive-code/measure.py)は別の新旧 3 組。各入力 112 回、
  4 回ずつ交互に実行。16 本は[前回](../2026-12-31-jit-creation/README.md)と同じ。
  [各組の中央値と累計](daily.csv)から[倍率と範囲](daily.txt)を求めた。
  個別の比較とは同居する入力と実行順が異なる。

## 検算と実行経路

- [経路の検査](path.rs)は時間を測らず、各入力で通常実行と観測実行を交互に 12 組。
  `ssa`、`compiled` は通常実行の SSA とそのうちの機械語による外側の反復数。
  `sends`、`stops`、`rollbacks` は同じ実行での SSA の要求、打ち切り、破棄の回数。
  `grouped_trace` と `native_trace` は観測実行の数値走査とそのうち機械語で処理した要素数。
  数値走査では両方の実行が生成条件に寄与する。SSA は観測実行では使わない。
  したがって表の行番号は通常実行だけを連続させた場合の生成回とは異なる。
  [旧版](path-base.tsv)と[新版](path-jit.tsv)の 108 組の出力を照合する。
- 経路の検査ではモジュールの読み込みを含まない厳格な入口を使うため、日常例 4 本から
  未使用の `use std::time::*` を除いた。時間の比較ではこの行を含む元の入力を使った。
  [追加の 5 本](cases/)と[変形例](variants.py)を合わせた 35 本を
  [Script と通常 VM と観測 VM](../2026-12-30-indexed-sums/check.rs)で照合し、
  新旧の[結果または診断](check.tsv)を比較する。負の除数、ゼロ除算、多倍長整数への移行、
  複数の送信、打ち切り、訪問回数の上限を含む。

## 実行した検査

```bash
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --lib machine::lanes::native::cache::tests -- --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --test cps_runtime ssa::inner -- --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --lib 'cps::program::machine::' -- --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf --test cps_runtime ssa:: -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j2
(cd lean && lake env lean --trust=0 ../notes/verification/2026-12-31-inner-loops/Inner.lean)
```

- レジスタ実行器の単体 238 件（走査の再利用 3 件を含む）、JIT 有効の統合 704・18・30・11 件、
  JIT 無効の SSA 関連 49 件が通過。ワークスペースの検査には組版の `Priced`、
  `letter` の既存の警告がある。
- [Inner.lean](Inner.lean) の 4 定理の使用公理は `propext`。
  各遷移と終了時の戻り値が正しいと仮定し、引数組の同時更新、成功時の上限と継続への受け渡し、
  失敗時に元の fold を選ぶ処理を扱う。ハンドラを含む Rust の変換や機械語全体の正しさは未証明。
- ワークスペース全体のテスト、Lean 全体の再ビルド、Wasm での動作確認は行っていない。

## 初回の経路を変更する前の比較

`FIRST=1` を付けると新版の適用範囲を `7d47af51ba..5b4d49d62e` に限定する。
最終版用のテストはこの場合だけ実行しない。最初の比較と再測定で旧版の
実行ファイルを共用した。両比較とも計測は新しいプロセスで開始した。
[最初の経路](first/path-jit.tsv)と[個別の比較](first/bench.txt)では、
最大公約数の 1・2 回目は SSA 命令を解釈し、3 回目の途中で機械語に切り替わった。
入力・演算・生成条件を変えずに、すでに整数用の経路で実行できる場合の予熱方法を変更した。
[日常例の最初の比較](first/daily.txt)でも初回の時間と生成後の時間を区別した。

計測では各比較につき Yuami の新旧各 6 プロセス、Python と Node 各 3 プロセスを使った。
計測用スクリプトの所要時間と終了コードは[初回](first/meter.tsv)と[最終](meter.tsv)に記録した。

最終版では計測に使った release ライブラリに既存の
[統合テスト](../2026-12-31-jit-creation/release.sh)を直接リンクして 704 件が通過した。
2 回の比較で 36 プロセス、計測コマンドの合計は 18.77 秒。
