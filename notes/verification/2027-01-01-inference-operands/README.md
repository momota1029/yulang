# 単純なパターンと引数を構文木から直接読む

2027-01-01。[依存関係の位置の復元](../2027-01-01-inference-sites/README.md)までを
取り込んだ `f66e8337b1c70e481597a7f162920d154a6d04a2` が基準。
パターンの変更を `6d24a0295e211f2c1ca8178e851bf76f906e3590`、
引数の変更を含めた最終候補を `99bf51d41b07d6499254e215e9dadbe80dd5e11e` で測った。
これらは測定時の識別子である。公開時には別作業の変更が先に入ったため、
[測定したツリーの復元](../2027-01-01-inference-reuse/archive.sh)で該当する差分を基準に適用し、
Git ツリーの ID が一致することを検査する。

## 結果

最終候補は再検査 43 入力のうち 41 入力で割り当て回数が減り、2 入力で同じだった。
一巡あたり **134,265 回（2.11%）、8,325,595 バイト（1.01%）減**。
うち大規模 3 例で 121,871 回減った。一巡後の生存バイト差は逆に 58,496 バイト増えた。
別枠の `weak` は 1,024 個の部分適用を公開する入力で、16,384 回（6.94%）減った。

| 版 | 43 入力の要求回数 | 要求バイト数 | 一巡後の生存バイト差 | 別枠 weak の要求回数 | カーソル生成標本 / 全標本 |
|---|---:|---:|---:|---:|---:|
| [基準](control.csv) | 6,362,530 | 824,661,298 | 32,358,591 | 236,189 | [11,165 / 28,341](control.txt) |
| [パターン](trial.csv) | 6,258,171 | 818,251,595 | 32,358,591 | 219,805 | [10,821 / 27,821](trial.txt) |
| [パターンと引数](final.csv) | 6,228,265 | 816,335,703 | 32,417,087 | 219,805 | [10,660 / 27,691](final.txt) |

[最終候補の 5 組](final.jsonl)では再検査が 3 組で短縮、初回 3 例は **4 組で増加**。
再検査の経過時間の変化率は中央値で −2.98%、初回は +0.79%。
再検査の割り当て削減が広い範囲で確認できたので両方の変更を残した。
各測定の変動が大きく、初回の悪化を含め、時間の変化が安定して出るかは未確定である。

各版の列は経過時間の中央値。変化率は対ごとに候補を基準で割って 1 を引き、
その中央値と最小・最大値を表示した。左右の中央値の比とは異なる。
短縮数は経過時間が短くなった組の数。

| 検査対象 | 基準 ms | 候補 ms | 経過時間の変化 % | 短縮数 / 5 | CPU 時間の変化 % |
|---|---:|---:|---:|---:|---:|
| 再検査 43 入力 | 958.01 | 920.23 | −2.98 [−14.24, +8.00] | 3 | −0.80 [−10.57, +5.04] |
| うち大規模 3 例 | 702.95 | 702.85 | −0.01 [−12.68, +9.87] | 3 | −0.13 [−9.49, +6.10] |
| 残り 40 入力 | 241.21 | 193.87 | −8.47 [−19.62, +7.65] | 3 | −2.92 [−14.39, +7.17] |
| 初回 3 例 | 1335.16 | 1209.62 | +0.79 [−9.40, +12.37] | 1 | +3.34 [−7.64, +8.31] |
| small | 0.82 | 0.74 | −4.55 [−9.23, +20.20] | 4 | −4.58 [−9.28, +20.10] |
| wide | 1.54 | 1.46 | −4.87 [−12.00, +4.50] | 4 | −4.91 [−11.88, +4.29] |
| weak | 22.20 | 24.33 | −2.00 [−3.12, +9.59] | 3 | −2.02 [−3.14, +9.55] |
| fields | 1.02 | 0.95 | −2.52 [−13.04, +5.89] | 3 | −2.47 [−12.99, +5.94] |
| cold-stats/stationarity | 589.37 | 544.70 | +2.56 [−7.58, +18.14] | 2 | +4.87 [−3.44, +13.58] |
| cold-stats/regression | 538.75 | 505.23 | +2.68 [−15.77, +6.20] | 2 | +2.68 [−15.84, +6.21] |
| cold-bioc/pcatools | 216.09 | 211.12 | −1.02 [−12.15, +62.88] | 3 | −1.01 [−11.74, +50.47] |

[パターンだけの 3 組](trial.jsonl)では、再検査の経過時間は −3.56% [−5.60, −0.46]、
初回は −7.21% [−7.60, +13.52]、別枠 `weak` は +9.90% [−10.41, +33.84] だった。
それぞれ同じ基準との比較であり、二つの候補の実行時刻もホスト負荷も異なる。
引数の変更だけの時間差は測っていない。割り当て回数はパターンだけの版からさらに 29,906 回減った。

## 核との対応と実装上の制約

[統合設計 §6](../../design/2026-12-15-unified-inference.md)の対象は解決済みの核である。
今回の変更では名前解決、束縛の意味、効果の制約と型判断を維持する。
[SiteContext](../../../lean/Yulang/SiteContext.lean) の検査順、
[LexicalPorts](../../../lean/Yulang/LexicalPorts.lean) の名前とポートの対応、
[ImmediateRows.immediate](../../../lean/Yulang/ImmediateRows.lean) の行の状態が変わらないという前提、
[DispatchMap](../../../lean/Yulang/DispatchMap.lean) の出現ごとの表現選択を境界にした。
Rowan からの取り出し、ガードの十分性、Rust がこれらの前提を満たすことは未証明である。
この追加分では Lean の定義も定理も変更していない。

### パターン

- [名前の読み取り](../../../crates/yu-core/src/effect/nominal/syntax/script/bindings.rs)を
  宣言、パターンの分解、仮引数の検査で共有する。不変の構文木で、子が識別子のパターン 1 個、
  その中の名前も 1 個の場合に限る。真偽値、別名、型注釈、参照は従来の検査に戻る。
  [分解](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/products.rs)では
  捨てる名前を登録せず、入れ子のフィールドで射影元が異なる場合は弱い型変数の対応を保つ。
- [仮引数](../../../crates/yu-core/src/effect/nominal/syntax/script/formals.rs)では、
  同じ型スコープにある直接の仮引数に限り、通常の名前解決と同じ候補表で
  どの名前にもコンストラクタが見えないときだけ、反例の探索を省く。
  親スコープを含め、曖昧な候補も検査する。途中で適用できないと分かった場合、
  そこまでの直接の仮引数を再走査する費用がある。入れ子の注釈は独立に訪問する。
- [リンク時のリテラル判定](../../../crates/yu-core/src/effect/nominal/syntax/script/linked.rs)では
  単純な束縛で右辺の演算子列に複数の項があれば、通常の初期化順に任せる。
  この場合は括弧を剥がす処理が列を変更せず、前置演算子も含めて先行公開の対象外となる。
  組の選択肢は、先頭が括弧のときだけ詳しく調べる。

### 引数と式

- [制約収集](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/immediate_rows.rs)で
  単独の整数、浮動小数点数、通常の局所変数を読み取る。演算子列から項まで、
  または ML 形式の引数から演算子列を経て項まで、各段に空白も含めて要素が 1 個だけあり、
  各要素のバイト範囲が等しい不変の木に限る。CPS の演算子列保存、選択位置の検査、
  キャスト、クロージャの出所追跡、特殊なマーカーがあれば従来の経路に戻る。
  局所関数や計算引数のある環境での名前の読み取りも同様である。
- [表現選択](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/representations.rs)では
  既存のポート番号と診断候補の印に 2 ビットの深さを加えた。ポートの配列要素が
  8 バイト以上であることをコンパイル時に検査する。各出現の保存サイズは変わらない。
  表のキーは元の位置、長さと子の種類である。式、演算子列、仮引数の登録順を保ち、
  実際に表現が選択された場合、診断の根拠が必要な場合、空リストを記録する場合に元の子を開く。
  各回の深さは最大 2。選択された出現を再び開く費用がある。

## 計測と再現

[前回の計測方法](../2027-01-01-inference-sites/README.md)に合わせた。
Linux x86_64、WSL2、Core i7-12700、Rust 1.100.1、`yu-core` の `syntax` 機能、
release、mimalloc、ディスクキャッシュ無効。比較する 2 プロセスを論理 CPU 10 に固定し、
先に実行する側を交代した。各比較で予熱 1 組を除き、パターンだけの候補は 3 組、
そのばらつきが大きかったため最終候補は 5 組を採用した。最終比較中は自分のテストを
一時停止した。他の作業も動く共有ホストでの測定である。

- [再検査](../2027-01-01-inference-cold/paths.sh)は例 26、スクリプト 4、生成 13。
  同じスレッドで 20 群の各所要時間を反復回数で割り、一巡分に合算した。
  初回は大規模 3 例それぞれに新しいスレッドを用意した。どちらも `check_at` と結果の破棄を測る。
  構文解析とリンクを含む。入力の読み込み、`Prelude::standard()`、スレッドの開始と終了は除外した。
  [別枠](../2027-01-01-inference-reuse/prepare.py)では幅の異なる積、部分適用、フィールド参照も調べた。
- 割り当ては各版を別プロセスで一巡させた。再割り当ても 1 回と数え、変更後の全サイズを含めた。
  `live_delta` は生存バイト数の初期値との差で、ピークと RSS は未測定。
  呼び出し元の標本は 43 入力に続けて別枠の `weak` も含む。233 回ごとに glibc で
  最大 24 フレームを取り、`nm` で分類した。インライン化の影響があり、標本数は目安である。
- 割り当て 3 プロセスと時間比較 2 回各 2 プロセスで計 7 プロセス。
  [経過時間](times.txt)は計 91.029 秒。ビルドと正しさの照合は別に実施した。

ルートから次の手順で保存した記録を集計できる。最後の行は[再現用スクリプト](reproduce.sh)。
利用可能な論理 CPU 番号を指定する。実測では専用のビルド先を再利用した。
スクリプトでは版ごとにビルドし直して一時ファイルを削除する。
測定時のツリーの復元、計測プログラムと生成入力の一致、保存した記録の再集計を確認した。
スクリプト全体での再計測は行っていない。

```bash
X=notes/verification/2027-01-01-inference-operands
R=notes/verification/2027-01-01-inference-reuse
python3 -B "$R/summary.py" "$X/trial.jsonl"
python3 -B "$R/summary.py" "$X/final.jsonl"
CPU=10 bash "$X/reproduce.sh"
```

## 正しさの照合

基準と最終候補で型検査 43 入力と公開型を含む 50 回の記録がそれぞれ一致した。
生成した 12,186 件でも検査結果、警告、公開型、診断と位置、Script 実行、
CPS コンパイルと実行の記録が変更前後でバイト単位で一致した。
下表の出力一致や実行差は同じ版の Script と CPS の比較である。

| 入力 | 総数 | 拒否 | 出力一致 | 中断一致 | CPS 対象外 | 両版にある実行差 |
|---|---:|---:|---:|---:|---:|---:|
| [既存の生成入力](differential.txt) | 11,003 | 5,804 | 5,178 | 12 | 8 | 1 |
| [局所関数と引数](cursors.txt) | 395 | 171 | 224 | 0 | 0 | 0 |
| [読み取り位置](sites.txt) | 314 | 167 | 147 | 0 | 0 | 0 |
| [パターンと引数](operands.txt) | 474 | 191 | 272 | 0 | 11 | 0 |

[追加の 474 件](cases.py)ではコンストラクタと同名の仮引数、注釈、捨てる名前、
入れ子の分解などを含めた。パターンだけの候補でも基準と一致した。
既知の `receiver0647.yu` では Script が `1` と改行を出力し、
CPS は同じ出力の後に `Err(Invalid)` となる。この差は残っている。

## 回帰検査

対象を絞った検査はパターンの変更時に 47 件、表現選択を加えた時点で 63 件、
回帰例の追加後に 66 件が通った。最終候補での結果は次の通り。

| 対象 | 成功 | 失敗 | 無視 |
|---|---:|---:|---:|
| `yu-core` の `::syntax::` | 1,177 | 0 | 17 |
| 統合テスト 30 本 | 2,360 | 0 | 1 |
| `cli_cps` の `linked::` | 27 | 0 | 0 |

公開時には `b5df0ad6f9` に載せ直した。パターンの変更は `39d915bafb`、回帰テストは
`3840bf1b4e`、引数を含めた版は `841f15a7ec` である。3 件の差分の一致を
`git range-diff` で確認した。測定時の最終候補と公開版で整形、依存グラフ、
ワークスペースと Wasm 向けのコンパイル検査が通った。公開版の `::syntax::` は
1,178 件が成功し、失敗 0 件、無視 17 件。統合テストと差分照合は測定時の版で実施した。
`Priced` と `letter` の未使用警告が残る。全パッケージの全テスト、Wasm の実行、
CLI の起動時間、制約ソルバー単独の時間、Lean の再検査は今回の対象外。

```bash
# リポジトリのルートで専用の CARGO_TARGET_DIR を指定して実行する。
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 RUST_MIN_STACK=33554432
ulimit -s 32768
unset YUAMI_CACHE YULANG_CACHE YUAMI_WIDE_PROBE YUAMI_WORKLOAD
# パターンだけの候補では末尾の ::graph::representations:: を除く。
cargo test --locked -j5 --lib -p yu-core --features syntax -- \
  ::formals:: ::bindings::parameter_shape:: ::rows::source:: ::linked:: \
  ::patterns:: ::graph::representations:: --test-threads=3
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace -j4
cargo check --locked -p yu-core --lib --target wasm32-unknown-unknown --features syntax -j4
cargo test --locked -j4 --lib -p yu-core --features syntax -- ::syntax:: --test-threads=4
cargo test --locked -j4 --features syntax -p yu-core --no-fail-fast \
  --test script_rows --test script_lists --test script_methods --test script_order \
  --test script_casts --test script_poly --test script_arrays --test script_weak \
  --test script_shape_diagnostics --test script_apply --test script_patterns \
  --test script_handlers --test scalar_choice_bindings --test tuple_choice_bindings \
  --test reference_member_selection --test cli_realms --test script_choice \
  --test role_demand --test role_receiver_constructors --test role_receiver_patterns \
  --test script_operation_callbacks --test script_reference_annotations \
  --test union_roles --test script_incremental --test script_modules \
  --test script_rule --test script_bind --test written_product_formals --test formal_scalar_choices --test attached_impl -- --test-threads=3
cargo test --locked -j4 --features syntax -p yu-core --test cli_cps -- linked:: --test-threads=2
```
