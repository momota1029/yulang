# 真偽値の寿命と直後の分岐

[前回](../2027-01-02-private-writes/README.md)は Script の非公開の代入・二項演算と
条件分岐を同じループに移した。[今回の計画](plan.md)では、各値を作った直後の読み手と、
書き込み先の古い値を調べた。

## 測定した仕事

[計数用ビルド](probe.py)で、代入・二項演算の出力と直後の `Unless` の入力が一致する回数を調べた。
出力が真偽値だったときの内訳は次のとおり。

| 入力 | 代入 | 演算 | 直後にその値で分岐 | うち書き込み先も同値 |
|---|---:|---:|---:|---:|
| 32 式 | 495,251 | 267,298 | 489,256 | 440,174 |
| 163 段落 | 127,163 | 62,270 | 114,933 | 100,939 |
| 小数表 | 4,096 | 10,288 | 8,192 | 8,190 |

[変更前](counts.txt) と [変更後](after.txt) の各行は真偽値、整数、文字列、小数、有理数の順。
各組は総数、書き込み先が同じ種類のタグなしスカラーだった数、さらに値も同じだった数。
文字列は同じ割り当て、小数は同じビット列を数えた。
`copy` は全経路での `copy_scalar` 呼び出しで、代入の一部と重なる。
`*_guard` は直後の同じレジスタを使う分岐、`*_next` は直後の代入または二項演算。
`forwarded` は実際に行った直接転送。集計は正常終了した Script のセッションごと。
別の実行経路で集計のない入力については、[観測を有効にした例](observed.txt)も[照合](after-effects.txt)した。

## 適用範囲

- [代入](../../../crates/yu-core/src/recursive/branch/vm/select.rs)は選ばれた入力だけを検査し、
  真偽値をローカルに保持する。二項演算も直接実行に成功した真偽値を使う。
  通知・退避・書き込みの順を維持する。タグなしの真偽値同士ならペイロードを更新する。
  タグや他種の値が残っていれば元のスロット全体を置き換える。
- [実行器](../../../crates/yu-core/src/recursive/branch/vm.rs)はセッション内の次の命令が
  同じレジスタの `Unless` の場合に限り、書いた値を分岐に直接渡す。偽なら通常どおり
  ハンドラと選択点を処理してから飛ぶ。別の PC からの進入、異なる入力、遅延計算の
  命令列の末尾、演算の中断や通常経路への切り替えでは直接転送しない。
- `Event::Private` は値の最終利用を保証しない。
  [分岐後の合流](../../../crates/yu-core/src/effect/nominal/syntax/script/registers.rs)でも
  条件を参照し、保存した継続と選択点には古い値が必要になる。値が同じでも書き込みの記録を残す。
  直接転送の有効期間は直後の 1 命令だけ。全体の生存解析やレジスタの削除は行わない。
  命令列、保存形式、ジャンプ先は不変。追加は真偽値ごとに次の命令を最大 1 つ見る定数時間の処理。
  次の命令が対象外だと参照が 1 回多い。追加の走査やヒープ確保はない。
- [BitStore.lean](BitStore.lean) は任意の通知・退避の成否を含む 1 書き込みと直後の分岐のモデル。
  成功時の更新後の状態と分岐先、失敗時の停止の一致を検査した。
  `#print axioms` は `propext` と `Quot.sound`。Rust の実装との対応や VM 全体は範囲外。

## 時間と命令数

測定基点は `3ba0735159`。i7-12700、Rust 1.100.1、release、syntax,pdf。
[実行部](../2027-01-01-vm-literals/worker.rs)は CPU 8 に固定し、検査済みプログラムから
毎回新しい VM を作る。原稿は組版命令を作るまで。出力の照合は時間に含めない。
各版を 1 組予熱し、組ごとに順序を変えた。短縮率は各組の `1 − 変更後 / 変更前` の中央値。
別々に求めた時間の中央値の比と異なることがある。

- [bit](bit.diff) は真偽値の直接更新のみ。[guard](guard.diff) は更新と直後の分岐への転送を行い、
  bit の試作で真偽値以外のリテラルを 2 回引いていた箇所も 1 回に戻した。
  2 版の差を分岐の転送だけには帰せない。[bool](bool.diff) はさらに整数・文字列の比較が
  真偽値を直接返すように共通の演算処理を分けた。
- 最初の 3 組（[bit](bit.csv)、[guard](guard.csv)、[bool](bool.csv)）は差の向きが揺れた。
  [3 版 60 組](compare.csv)は全順列を 10 周、[4 版 96 組](four.csv)は順序の偏りを抑えた
  ラテン方格を 24 周。並行ビルドがあり、32 式は 4 版の変更前だけでも 56〜109 ms と幅がある。
  どちらも guard が本文と小数表で短縮した。bool は命令数の減少が大きい一方、小数表が遅くなった。
  **guard を採用**し、演算処理の変更は見送った。

| 変更前に対する短縮率 | 32 式 | 163 段落 | 小数表 | 回帰分析 |
|---|---:|---:|---:|---:|
| guard、60 組 | −0.8% | +3.4% | +7.5% | +0.1% |
| bit、96 組 | +0.0% | −0.6% | −0.2% | −0.2% |
| guard、96 組 | −1.0% | +5.9% | +2.4% | −0.2% |
| bool、96 組 | +1.0% | +2.6% | −3.0% | −1.4% |

### ビルド負荷低下後の [2 版 128 組](confirm.csv)

時間は 1 回あたりの ms、中央値 [最小, 最大]。最終 2 行は変更経路を使わないレジスタ実行の対照群。

| 入力 | 変更前 | guard | 短縮率 | 短縮した組 |
|---|---:|---:|---:|---:|
| 32 式 | 47.18 [43.17, 59.03] | 46.71 [42.13, 60.84] | +1.4% | 81 |
| 163 段落 | 13.89 [12.39, 20.56] | 13.71 [11.79, 17.11] | +2.4% | 93 |
| 小数表 | 2.990 [2.773, 4.770] | 2.982 [2.752, 3.840] | +0.3% | 69 |
| 回帰分析 | 0.745 [0.605, 1.359] | 0.738 [0.608, 1.152] | +0.4% | 64 |
| 効果 | 0.00120 [0.00111, 0.00255] | 0.00119 [0.00110, 0.00266] | +0.8% | 72 |
| グループ別集計 | 0.01378 [0.01287, 0.02130] | 0.01408 [0.01335, 0.01723] | −2.0% | 33 |

組版命令の生成では本文で最も一貫して短縮した。数式は負荷によって差の向きが変わり、
ほかの実行経路でも 2% 程度の差があるので、小幅な改善の一般化は避ける。

### CLI 起動から PDF 保存と終了まで

[初回・保存済み・表題変更](cli.csv)は 3 組。初回の時間の中央値は数式 411 → 396 ms、
本文 381 → 377 ms。保存済みと表題変更は組ごとの短縮率の中央値がそれぞれ
数式 +0.2%、+2.2%、本文 +0.6%、+2.4% だった。

[保存済みの追試](restart.csv)は同じ保存先で 15 組。キャッシュ時刻、ページ数、PDF を照合した。
数式では 11 組短縮、本文では 6 組短縮。本文の悪化を含め、CLI 全体の改善は確認できない。

| 原稿 | 変更前 ms | guard ms | 短縮率 |
|---|---:|---:|---:|
| 32 式 | 88.15 [81.16, 102.73] | 83.07 [80.11, 92.28] | +5.5% |
| 163 段落 | 60.04 [53.19, 93.70] | 67.82 [52.94, 98.95] | −5.2% |

[Cachegrind](ir.txt) は 32 式の保存済み CLI を CPU 4 で各 1 回。
動的命令数は変更前 852,992,602、bit 840,153,133、guard 831,860,732（2.5% 減）、
bool 824,969,388。guard の `copy_scalar` は 43,777,110 → 31,395,835、
`Slot` の破棄は 30,569,283 → 20,405,613 命令。
真偽値での汎用コピーは 554,635 → 59,384 回になった。
整数の汎用コピーは 872,616 回残り、うち 577,413 回は同値。
整数の一致判定には桁の比較が必要なので、ここでは比較処理を加えていない。

## 検証と再現

- [回帰テスト](../../../crates/yu-core/src/recursive/branch/vm/select/tests.rs)では
  分岐への直接進入、異なる条件、後続の再読、同じ真偽値の上書きの記録、タグの消去と復元を検査した。
- 計測用 CSV 全 5,230 行で入力・実行条件別のハッシュが一致した。
  [既存原稿](exact.tsv)と[追加の数式](extra.tsv)の PDF 13 件がバイト単位で一致し、
  不正入力 5 件の診断、終了状態も一致した。
  組版変更の取り込み後も、`5a48b4751c` の dev ビルドで最適化の有無を比較し、
  同じ 13 件と 5 件の一致を確認した。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked`、
  `cargo check -p yu-playground --locked --target wasm32-unknown-unknown` に成功。
  変更対象外の `Priced` と `letter` の未使用警告が残る。
- 下記の検査は並行の型推論テストと組版の変更を含む `5a48b4751c` に載せ直して実施。
  VM・保存・収集器・推論 266 件、CLI 4 件、原稿編集 4 件、遅延組版 3 件、
  選択・効果・継続 114 件。ローカルではワークスペース全テスト、Lean 全体、
  ブラウザ実行は未確認。上の時間と命令数は載せ直す前の測定。

```sh
# Use the same eight fonts as in replay.sh for YUMARK_FONTS.
ulimit -s 65536
check_yuami_guards() {
    cargo test -p yu-core --locked -j2 --features syntax,pdf "$@"
}
check_yuami_guards --lib -- recursive::branch:: script::cache:: check_collector_graphs script::rows::graph::envelope::tests:: --test-threads=2
check_yuami_guards --test cli_cps -- print deferred_diagnostics --test-threads=1
check_yuami_guards --test yumark_session -- repeated_math_after_edits ams_diagrams_and_run_in_titles linked_math_reflows a_deferred_figure --ignored --test-threads=1
check_yuami_guards --test yumark_chapters -- deferred:: --test-threads=1
check_yuami_guards --test script_choice --test script_handler_state --test script_resumed_hygiene --test script_escape --test script_packets -- --test-threads=2
(cd lean && lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2027-01-02-slot-lifetime/BitStore.lean)
```

[再現スクリプト](replay.sh)はリポジトリのルートから、未使用の出力先を指定して実行する。
Node、Poppler、taskset が必要。`COUNTS` は変更前と採用版の計数、`INSTRUCTIONS` は
Cachegrind による再起動の命令数の検査。

```sh
COUNTS=1 INSTRUCTIONS=1 bash notes/verification/2027-01-02-slot-lifetime/replay.sh /tmp/yuami-guard
```

実験時の計測は準備後の実行 90 起動、CLI 112 起動、計数 48 起動（試作と再確認を含む）、
Cachegrind とその準備 8 起動で計 258 起動。合計 5 分程度。ビルドと単発の正誤検査を除く。
