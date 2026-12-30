# 同梱ライブラリの初期化後に決まる型を再利用する

[前回](../2026-12-30-embedded-headers/README.md)は、初期化前に解ける関数の見出しを
ネイティブの CLI に埋め込んだ。統計と AMS 組版を併用する
[原稿](../2026-12-30-embedded-headers/report.yu)では、同梱側の関数 692 件のうち
432 件が該当した。初期化後に再検査する関数はプロセスごとに解いていた。

今回は同じ 14 構成について、検査と実行準備の各 1 通り、合計 28 通りの記録に、
後から型が決まる関数の見出しと実行用の判断を加える。初期化の順序と
再検査する関数の決定は、実際の利用側のプログラムで行う。
[設計と Lean の仮定](../../design/2026-12-22-inference-cost.md)を参照。

## 比較方法

Linux x86_64、Intel Core i7-12700、rustc 1.100.1、ネイティブの release、
機能は `syntax,pdf`。比較元は `e69a7de56c` の埋め込み済み CLI。
両方の版の作業ツリーで、それぞれ独立した出力先を用意する。

```sh
export CARGO_TARGET_DIR="$(mktemp -d)"
export YUAMI_STANDARD_HEADERS="$CARGO_TARGET_DIR/standard.headers"
bash scripts/release/build-checked.sh
```

両方のビルドで得た `$CARGO_TARGET_DIR/release/yuami` の絶対パスをそれぞれ
`BEFORE`、`AFTER` に指定する。以下は今回の版のルートから実行する。

```sh
v=notes/verification/2026-12-30-delayed-headers
YUAMI_CACHE=off "$BEFORE" check notes/verification/2026-12-30-embedded-headers/report.yu
taskset -c 15 python3 "$v/compare.py" "$BEFORE" "$AFTER"
python3 "$v/equivalence.py" "$BEFORE" "$AFTER"
```

[比較スクリプト](compare.py)はプロセス起動から `check` 終了までを測る。
実行キャッシュを無効にし、毎回別のプロセスで正常終了と出力が空であることを確認する。
比較元の初回起動は処理箇所を絞るためのサンプリングと兼ねたため時間集計に含めない。
[記録](paired.tsv)の組 0 は変更後のウォームアップ。組 1 から 3 では実行順を交互に変える。
OS のファイルキャッシュは消去しない。入力は 204 バイトの原稿 1 件で、
統計だけの例や PDF 生成の所要時間を測るものではない。

## 結果

比較スクリプトと、そこから起動する両版の CLI を同じ論理 CPU（今回は 15）に固定した。
再現時には利用できる CPU 番号を指定する。経過時間に加え、子プロセスの
ユーザー時間とシステム時間の和を記録した。

| 埋め込んだ型情報 | 経過時間の中央値 (ms) | 最小 (ms) | 最大 (ms) | CPU 時間の中央値 (ms) |
| --- | ---: | ---: | ---: | ---: |
| 初期化前の見出し | 371.175 | 303.030 | 379.610 | 370.667 |
| 初期化後の検査も含める | 282.547 | 281.269 | 303.712 | 282.107 |

経過時間の中央値の差は 88.628 ms（23.9%）。組ごとの短縮率は順に
7.2%、25.6%、18.2% だった。同じマシンで別の作業も進んでおり、
比較元のばらつきも大きい。異なる時点や CPU 条件で測った前回の短縮率との
合算や、他の入力での改善率の推定には使えない。

## 費用

記録の本体は 8,663,952 バイトから 14,438,616 バイトになった。
実行ファイルは 66,508,520 バイトから 72,597,736 バイトへ、
約 5.81 MiB（9.2%）増加した。今回のビルドで作った本体全体が新しい
CLI のバイト列に含まれ、比較元には含まれないことを確認した。

同梱ライブラリの初期検査と追加の記録は一つの参照グラフとして符号化する。
一致した構成だけを復号する。初期化後の再検査では通常と同じ依存グラフと
強連結成分を作り、対象となる成分の訪問順と宣言位置を照合する。
以前の記録から今回までに通常検査で増えた束縛の照合は、各束縛につき 1 回。
生成時には初期化の区切りごとに参照の表を並べ替える。
利用時には区切りごとに保存された位置をまとめて引き直すため、
途中で条件が一致しなくなる場合は使われない位置の復元費用もかかる。

## 再利用の照合

dev でビルドした記録を読み、ライブラリ内の直前の検査結果を毎回破棄して
`prechecked_distribution_reads_real_clients_from_an_empty_cache` を実行した。
初期の見出しが実際に利用されたことを確認したうえで、追加分は
復元が完了した時点で数えた。表の数は初期化前の見出しを含まない。

| 入力 | 型検査で追加復元した関数 | 実行準備で追加復元した関数 |
| --- | ---: | ---: |
| 待ち行列（queue_lengths） | 75 | 75 |
| 時系列（stationarity） | 60 | 60 |
| AMS 原稿 | 78 | 78 |
| 数式入り AMS 原稿 | 78 | 78 |
| 統計入り AMS 原稿 | 112 | 112 |

数は入力やビルドに依存する。試験では少なくとも 1 件の追加復元を要求し、
この表の件数は固定していない。初期化による出力が 1 回だけ発生し、
型が不適合な呼出しの位置と内容が通常検査と一致する例も確認した。
利用側で局所的な参照を割り当てた例では初期の見出しだけを利用し、
追加分は通常検査を行った。

```sh
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export CARGO_TARGET_DIR="$(mktemp -d)"
export YUAMI_STANDARD_HEADERS="$CARGO_TARGET_DIR/dev.headers"
YUAMI_BUILD_PROFILE=dev bash scripts/release/build-checked.sh
cargo test --locked -p yu-core --features syntax,pdf --lib -- --ignored prechecked_distribution_reads_real_clients_from_an_empty_cache --nocapture --test-threads=1
```

[前回の関連試験の手順](../2026-12-30-embedded-headers/README.md)から、
見出し・キャッシュ・再検査の単体試験、CLI・統計の抜粋、宣言順の試験、
外部配布のインターフェイスとキャッシュの試験を選んだ。

Lean では対象モジュールをビルドし、対象の公理監査を行った。

```sh
cd lean
lake build --wfail Yulang.ModuleInterfaceCache
{ echo 'import Yulang.ModuleInterfaceCache'; grep '^#print axioms Yulang.ModuleInterfaceCache\.' Audit.lean; } | lake env lean --trust=0 --stdin
```

`CheckedPrefix.Bundled.Delayed.replay_exact` は公理に依存しない。
復元できた各成分が通常検査と同じ状態を作るという `TrustedSteps` を前提に、
初期化と利用側の処理を挟む検査列全体の結果が同じであることを示す。
Rust の記録処理がその前提を満たすことは未証明である。

## 検証範囲

[出力の比較](equivalence.py)では、dev は埋め込みの有無、release は初期化前だけを
記録した版と今回の版を比べた。各 14 例で期待した終了状態となり、
標準出力・標準エラー出力・生成した TeX が一致した。型の表示、誤った引数、
初期化を伴う値の捕捉、局所変数の更新、別のモジュール構成、待ち行列・時系列・
PCAtools の実行、3 種類の原稿と子ファイルを持つ 2 例を含む。

- dev で再利用の照合 1 件、関連する単体試験 67 件、CLI 4 件、統計 7 件、
  宣言順と初期化 29 件、外部配布物のインターフェイスとキャッシュ 20 件が通過した。
  既存の時間計測専用テストは実行していない。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
  `yu-core` の `syntax` 構成でのネイティブと `wasm32-unknown-unknown` の
  ライブラリ検査が通過した。`Priced` と `letter` に既存の未使用警告がある。
- 統計を含む全テスト、Lean の全モジュール、他の OS では検証していない。
