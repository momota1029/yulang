# 仮引数の読み取りと部分適用の推論

2026-12-16。基準版 `463c4d9e7`、変更版 `eb0201483`。
[前回](2026-12-16-closure-interfaces.md)と同じ行内列と通常の関数で比較した。

## 共有する範囲

基準版の別定義 1,024 葉で採取した 292 スタックのうち 120 本が関数適用 `Driver::apply` を含んだ。
インライン化の影響があり、他の処理と重なる。そこで、同じ宣言を適用するたびに
再計算していた部分を調べた。

- [仮引数](../../crates/yu-core/src/effect/nominal/syntax/script/effects/callback.rs)の構文ノードをキーとして、
  コンパイル中の宣言環境の中だけで名前、計算引数の注釈、関数の入出力と許可を再利用する。
  呼び出しごとに値を検査し、呼び出し元の捕捉範囲と許可から境界を作る。
  参照の束縛や分解が必要なパターンは従来の経路を使う。
- [名前](../../crates/yu-core/src/effect/nominal/syntax.rs)は不変な構文木の直接のトークンを読む。
  空白とコメントを除いて識別子がちょうど一つなら文字列を借用できる。
- [部分適用](../../crates/yu-core/src/effect/nominal/syntax/script/rows/stored/partial.rs)の再利用候補では、各引数が単独の大域関数値であることを
  確認済みのため、同じ引数列を再走査せずに `ValuePrefix::application` を呼べる。
  既定値の有無は各仮引数で最初に必要になったときに調べる。
  デバッグビルドでは通常の値制限の判定との一致を検査する。

宣言の読み取りを初回に寄せるため、共有する表の項目数は対象となる仮引数の数に比例する。
呼び出し元ごとの値や結果を保持しない。§6 の解決済みの式、代入、実行環境は従来どおりで、
[PrefixCache.intern_sound](../../lean/Yulang/PrefixCache.lean) の入力スキームの復元条件は残る。
Rust の構文の読み取り、宣言の解決、値制限の判定がこの条件を満たすことは未証明。
今回は §6 の未対応項目に変化なし。

## 比較

[手順とプローブ](2026-12-16-row-projection/README.md#再現)に従い、両版の
`inline_probe` を release ビルドしてリポジトリのルートで実行する。

```sh
python3 -B notes/verification/2026-12-16-row-projection/compare.py --interfaces "$before" "$after"
```

Linux x86_64、Core i7-12700、rustc 1.100.1、CPU 固定なし。
各入力で 1 組の予熱後、順序を交互に変えて 3 組。公開型、実行結果、標準出力は予熱を含め毎回一致。
`Prelude::inspect_at` の構文解析、推論、公開型の取得、実行コード生成を含む。
プロセス起動、ファイル読み込み、prelude 準備、VM 実行、組版は除く。単位は ms、中央値（最小–最大）。

| 入力 | 基準 | 変更後 | 短縮率 |
| --- | ---: | ---: | ---: |
| 別定義の単語 256 葉 | 36.48（35.13–36.65） | 31.88（29.23–32.31） | 12.6% |
| 別定義の単語 512 葉 | 70.69（69.84–73.10） | 63.61（61.51–65.95） | 10.0% |
| 別定義の単語 1,024 葉 | 142.21（139.64–143.75） | 121.01（120.98–123.28） | 14.9% |
| 別定義の混在 512 葉 | 92.62（87.51–93.37） | 82.36（81.04–94.62） | 11.1% |
| 既存の 3 定義を反復 1,024 葉 | 135.00（129.29–137.33） | 125.62（112.30–130.71） | 6.9% |
| 通常のクロージャ 512 組 | 15.85（15.46–17.06） | 14.35（14.07–14.40） | 9.5% |

別定義の単語を倍にしたときの時間は 2.00 倍、1.90 倍。
1,024 葉で全体を葉数で割ると約 118 μs/葉。二つの描画先を含む入力全体での平均であり、
一回の辞書検索時間や一般の文書での線形性を示すものではない。
途中版の同じ 1,024 葉では基準 128.26 ms、変更後 118.37 ms だった。
負荷による変動があるため各比較内での差のみを見る。

## 時間の内訳

別の計測用ビルドで `compare.py` の `program(1024, distinct=True)` を 1 回予熱後に 3 回処理した。
[compile_reporting](../../crates/yu-core/src/effect/nominal/syntax/script.rs) のループで `Instant` を使い、次の区間を一文書ごとに累積した。
計測コードは製品に含めていない。

| 区間 | 中央値（最小–最大）、ms |
| --- | ---: |
| 束縛の `check_root` | 33.40（33.35–34.06） |
| その他の `check_root` | 0.08（0.08–0.10） |
| 束縛の `statement` | 6.54（6.40–6.89） |
| 末尾の式の `expr` から結果の登録まで | 36.19（34.86–39.59） |
| `inspect_at` 全体 | 113.84（113.80–120.93） |

区間外に構文解析、宣言の処理、後段の解決などがある。
末尾には `ready` と HTML・印刷用の二つの描画結果を出す `say` がある。
この区間は特殊化中の検査も含む。二項の `JoinInline` は左右の出力を受け取り、
HTML では括弧と `joined` の操作を生成する。格納を多分木に変えても、
元の二分割と各結合の位置を保つ限り、一描画先につき結合は 1,023 回。多分木の測定は行っていない。

計測はスタック採取 1、途中版と最終候補の比較各 2、区間計測 1 の計 6 プロセス。
ビルドを除いて合計 1 分未満。比較 2 回はそれぞれ 3.60 秒、3.87 秒、区間計測は 0.49 秒。

## 回帰検査

[script_poly](../../crates/yu-core/tests/script_poly.rs) に、同じ関数を異なる handler の下で呼び、
最初の handler を再び使う例を追加した。順に `(10, 32, 10)` を得た。
以下の検査が成功した。単体 10 件、結合 839 件。全 workspace のテスト、
Lean の再検証、固定集合と Y2 原文の再集計、Typst との直接比較は行っていない。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
cargo test -p yu-core --features syntax --lib plans::batch -- --test-threads=2
cargo test -p yu-core --features syntax --test script_modules --test script_order \
  --test script_rows --test script_poly --test script_handlers --test script_methods \
  --test script_handler_state --test script_weak --test script_operation_callbacks \
  --test script_stored_arrows --test scripts -- --test-threads=3
```
