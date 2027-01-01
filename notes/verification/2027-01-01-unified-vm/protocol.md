# 継続への置換の検査と再現

比較対象は d2a04cf93f と 99c9bf0e37。初版は 0cf43d8a3e。作業場所を別にし、Yuami の実行用キャッシュを
両方で無効にした。計測用の実行ファイルには命令回数の記録を入れていない。

## 再現

この記録を含む checkout のルートで、未使用の出力先と、利用できる論理 CPU 番号を指定する。
Linux x86-64、Git、Rust、Python 3、GNU time、taskset を使う。
[再現スクリプト](replay.sh)は対象版の Git オブジェクトを取り出し、
出力先の下に作る一時ディレクトリにビルドする。終了時にそのディレクトリを削除する。
初版を比較する場合は別の出力先を使い、4 番目の引数に 0cf43d8a3e を指定する。

```bash
bash notes/verification/2027-01-01-unified-vm/replay.sh /tmp/yuami-graph 2 0
```

- [入力](../2027-01-01-vm-placement/prepare.sh)の 148 本に
  [幅や例外などの 7 本](../2027-01-01-vm-paths/special.py)と
  [テストから抽出する 8 本](coverage.py)を加えた。
  [CLI 照合](check.py)では 163 本それぞれで 4 構成の終了成功、標準出力と標準エラーの
  バイト列の一致を調べる。control では既存の数値、残りは期待出力ファイルとも照合する。
- [実行と観測](observe.rs)では各プログラムの入口が Registers であることを確認する。
  深さ 0、1、2、8、65536 の順に、各上限で観測と通常実行を行う。
  [照合](verify.py)は同一機能構成で新旧の全出力、エラー、観測レポートを照合する。
  ネイティブコードの生成時間だけ 0 にそろえる。成功時の観測には要求ごとの操作、
  ハンドラ表と設置番号の列が含まれる。失敗時の API から得られるのはエラーだけである。
  通常実行と観測の結果、機能構成間の通常実行の結果も照合する。
- [診断用ビルド](probe.sh)では開発用の syntax,pdf,jit で 75 本を実行する。
  [基準](../2027-01-01-vm-paths/count.py)と[置換後](count.py)のそれぞれで、
  実行器の入口ごとに対応する元の命令を数える。
  1 回の入口で完了した専用の計算の内部や、その場で渡した結果の受け取り側は数えない。
  新しい表の先頭に + の付く行は、入力ごとの静的な命令数、Rust の型のサイズ、
  直接つないだ辺の回数を表す。型のサイズは各列を参照する。合計欄は 75 本の単純和。
  [集計](summary.py)で入口数と、命令列とグラフの要素のバイト数を入力別に出す。
  元のベクタの未使用容量、アロケータの管理領域、定数、引数表などは含めない。
- [実行部分](compare.sh)と[起動込み](launch.sh)の計時区間、入力、単位と速度比の集計は
  [前回](../2027-01-01-vm-paths/protocol.md#対象と区間)と共通である。
  通常リンクに限定し、CPU 2 と 0 で機能構成の順番を変えた。
  コンパイル時とキャッシュからの読込時に継続を組み立てる費用は
  コンパイル済みプログラムの実行時間に含めない。起動込みではキャッシュを切っているため、
  コンパイルを含む。計時時の CSV では base と jit が新旧の比較に使われており、
  base は変更前、jit は変更後を指す。機能の有無はディレクトリ名に示す。

## テスト

```bash
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
cargo fmt --check
cargo xtask check-graph
cargo test --locked -j4 -p yu-core --features syntax,pdf,jit --lib -- cps::program:: script::cache:: --test-threads=3
cargo test --locked -j4 -p yu-core --features syntax,pdf,jit --no-fail-fast \
  --test cps_runtime --test cli_cps --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=3
cargo test --locked -j4 -p yulang-dap --test execution -- --test-threads=3
cargo check --locked -j4 --workspace
cargo test --locked -j4 -p yu-core --features syntax,pdf --test cps_runtime -- --test-threads=3
cargo check --locked -j4 -p yu-playground --target wasm32-unknown-unknown
(cd lean && lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2027-01-01-unified-vm/Arguments.lean)
bash notes/verification/2027-01-01-unified-vm/play.sh
```

release の JIT 有効版では [直接リンクする手順](../2026-12-31-series-folds/release.sh)で
計時用のライブラリを cps_runtime にリンクする。Wasm と Playground の[一括検査](play.sh)では
[既存の検証手順](../2027-01-01-vm-entry/protocol.md#検証手順)を使う。
一方はレジスタプログラムを Wasm で直接呼び、もう一方は Playground の公開入口を使う。

通常版の release も同じライブラリにリンクして調べた。通常版のビルド先で
`bin` を release ディレクトリ、`out` を新しい実行ファイルのパス、
`YU_SYNTAX_RLIB` を同じ版の yu-syntax の rlib に設定して実行する。

```bash
export YU_SYNTAX_RLIB
sed -e 's/--extern "tempfile=/--extern "yu_syntax=$YU_SYNTAX_RLIB" --extern "tempfile=/' \
    -e 's/--cfg .feature="jit". //' notes/verification/2026-12-31-jit-creation/release.sh |
    bash -s -- "$bin" "$out"
```
