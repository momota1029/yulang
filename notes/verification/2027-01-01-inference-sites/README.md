# 依存関係の読み取り位置を必要なときに復元する

2027-01-01。[前回の変更](../2027-01-01-inference-cursors/README.md)を含む
`560e89fc40dd9cebb930a707250a26ab912ae101` を基準にした。
最初の候補は `ce3b99a21edcc668976880810f98a63df57c6fb2`、
最終候補は `bf5dc51a8f36e1c3458409b5ca7841ee5fab7ee4`。
計測中に進んだ別ブランチの変更は含まない。
公開後も[再現用スクリプト](../2027-01-01-inference-reuse/archive.sh)で
測定時の各 Git ツリーを復元し、ツリーの一致を検査する。

## 結果

[最終候補](final.jsonl)は再検査 43 入力と初回 3 例のそれぞれで、経過時間と CPU 時間が
5 組中 3 組で短縮した。再検査の経過時間は最初の 3 組で短縮し、後の 2 組で増えた。
初回は逆に後の 3 組で短縮した。共有ホストでばらつきが大きく、時間の短縮幅は確定できない。
割り当て要求とその総量が減り、再検査と初回の両方で中央値が改善したことから最終候補を残した。

特に `weak` は別枠で 5 組中 4 組が遅くなった。初回の `regression` の経過時間も中央値で
20.25% 増えた。これらの原因は切り分けていない。大きい 3 例と残りの 40 入力とでは
割り当て削減幅にも差がある。すべての入力が同程度に速くなるという結論は出せない。

各版の経過時間はそれぞれの中央値。変化率は各組で候補を基準で割って 1 を引き、
その中央値と範囲を記した。左右の中央値の比とは異なる。

| 検査対象 | 基準 ms | 最終候補 ms | 経過時間の変化 % | CPU 時間の変化 % |
|---|---:|---:|---:|---:|
| 再検査 43 入力 | 1874.549 | 1691.085 | −4.989 [−12.393, +5.684] | −3.777 [−12.791, +5.953] |
| うち大きい 3 例 | 1409.579 | 1343.806 | −12.552 [−13.964, +8.193] | −9.318 [−14.892, +6.575] |
| うち残りの 40 入力 | 372.519 | 370.453 | −1.416 [−6.776, +29.463] | +1.314 [−4.211, +30.230] |
| 初回 3 例 | 2645.112 | 2386.907 | −5.744 [−23.941, +11.968] | −6.292 [−19.874, +11.373] |
| 初回 stationarity | 1279.410 | 884.833 | −13.554 [−41.341, +65.056] | −14.325 [−37.996, +62.097] |
| 初回 regression | 814.824 | 992.403 | +20.248 [−33.182, +32.183] | +20.228 [−31.803, +34.819] |
| 初回 pcatools | 412.335 | 404.920 | −24.623 [−40.248, +3.452] | −17.901 [−41.952, +3.622] |
| 別枠 small | 1.711 | 1.501 | +0.425 [−39.929, +23.423] | +0.306 [−17.436, +23.434] |
| 別枠 wide | 2.455 | 2.194 | −0.981 [−21.264, +26.359] | −1.090 [−20.091, +26.168] |
| 別枠 weak | 33.187 | 34.248 | +11.295 [−3.485, +22.453] | +11.292 [−5.395, +22.388] |
| 別枠 fields | 1.830 | 1.820 | −0.235 [−3.191, +5.866] | −0.414 [−3.104, +5.691] |

[最初の候補](trial.jsonl)は再検査 43 入力の CPU 時間が −7.018% [−18.305, −3.514]、
初回 3 例で −14.568% [−16.857, −5.714] だった。別枠の `weak` は
+32.061% [+19.742, +466.941] と極端な値を含む。
最終候補では位置の復元を繰り返し得る処理と引数の再走査を減らし、同じ基準に対して再計測した。

### 割り当て

43 入力を一巡すると割り当て要求は **203,418 回（3.10%）減**、
要求サイズは **10,675,526 バイト（1.28%）減**。一巡後に生存しているバイト数も
594,880 バイト減った。回数は 31 入力で減少し、11 入力で同じ、`16_grouped_file` は 25 回増えた。
大きい 3 例では計 195,331 回（3.63%）減、残りの 40 入力では計 8,087 回（0.69%）減。

| 対象 | 割り当て要求回数 | 要求バイト数 | 一巡後の生存バイト差 | Rowan のカーソル生成標本 / 全標本 |
|---|---:|---:|---:|---:|
| [基準](control.csv) | 6,565,990 | 835,336,363 | 32,953,384 | [11,692 / 28,200](control.txt) |
| [最初の候補](trial.csv) | 6,368,877 | 825,065,011 | 32,358,504 | [10,849 / 27,354](trial.txt) |
| [最終候補](final.csv) | 6,362,572 | 824,660,837 | 32,358,504 | [10,781 / 27,327](final.txt) |

依存関係を調べる `Walk::node` が最初の呼び出し元と推定されたカーソルの標本は
995 → 421 → 404 件。`Source::expr` は 921 → 940 → 902 件と差が小さい。
実際の要求数は全体で数えており、個別の呼び出し元については標本数だけを示す。

## 変更と制約

[前回の計測](../2027-01-01-inference-cursors/README.md)では、依存関係の走査で名前を
記録する時点で [Rowan のカーソル](https://docs.rs/rowan/0.15.17/src/rowan/cursor.rs.html)を作っていた。祖先の走査用カーソルもそこから
参照される。特に自由変数を使うたびに `Walk::node` でその経路を作る費用を調べた。

[型推論の統合設計 §6](../../design/2026-12-15-unified-inference.md) と
[宣言の順序](../../../spec/02-declarations.md) に従い、宣言を調べる範囲、
名前を隠す期間、初期化順序、エラー位置は維持する。リンク後の値、推論結果、
読み取りが解決できないという判定は共有しない。別のスコープや編集後の状態で再利用してよいのは、
元の構文に結び付けられた出現情報だけである。

Rowan の [SyntaxNodePtr](https://docs.rs/rowan/0.15.17/rowan/ast/struct.SyntaxNodePtr.html#method.try_to_node)
も検討した。復元に親のない根を要求する。ここでは既定値のような部分木を起点にして、
名前解決のたびにファイルの根から降り直す処理を避けたい。また名前を読むだけであれば、
緑のトークンを共有すれば木をたどらずに済む。

### 最初の候補

- [依存関係の走査](../../../crates/yu-core/src/effect/nominal/syntax/script/bindings/dependencies.rs)
  は出現順に、自由な名前を記録する。パス、ルール、空トークンと編集可能な木には元のトークンを使う。
  不変の木の通常の名前には[読み取り位置](../../../crates/yu-core/src/effect/nominal/syntax/script/bindings/dependencies/site.rs)
  として走査を始めた木、緑のトークンへの共有参照、トークンの開始バイト、
  先行空白も含む式の開始バイトを記録する。引数の既定値が本体の外側にあっても、
  その既定値の走査を始めた木に戻れる。名前の重複と順序は残す。
- 宣言番号のある名前解決では `Link::value_key` が番号と名前を使う。
  `bundled.local` は構文木の所属元も必要とする。診断を破棄するスケジューラの非修飾名に限り、
  この二つの条件を満たす走査の起点を `global_at` に渡す。依存の記録、遅延値の取得、
  未初期化スロットの扱いは同じ解決処理に残す。リンクがあり宣言番号のない場合は
  `header_owner` や `header_key` が祖先や位置に依存するので、実際の出現位置で解決する。
- 位置が必要なら `covering_element` でトークンの先頭 1 バイトを含む要素を取る。
  UTF-8 の途中を文字列として切り出す操作はない。自己呼び出しの判定では
  [Rowan 0.15.17 の等値判定](https://docs.rs/rowan/0.15.17/src/rowan/cursor.rs.html#299-305)と同じ緑のトークンの同一性と絶対位置を使う。
  インポート済みの表現の照合では式の先頭を使う。編集用の再利用宣言には従来どおり
  項目内の相対位置だけを保存し、移動後は新しい項目から参照を開く。
- 各記録は従来のトークンへの単独の参照より大きくなる。名前の参照に追加のヒープ確保は不要で、
  発生箇所への経路ごとの割り当てを省く。名前参照と位置の取得は定数時間。
  カーソルの復元は起点からの深さと、各段でバイト位置を含む子を探す費用に依存する。
  全出現を毎回復元すると、深い木で共通の祖先を繰り返し開くことになる。
  読み取りを選ぶ深さの索引と、入れ子の宣言の区間を共有する仕組みは維持した。

### 最終候補

- 宣言番号のないリンク済みの宣言では、この復元を繰り返さずに済むよう、
  新たな走査の時点で通常の名前にも位置付きトークンを使う。入れ子の読み取り列が既に
  あるときはその列を優先し、番号がなければ必要な出現を復元する。
  修飾名のない宣言は `std` の非公開名の検査対象にならない。検査時も修飾された読み取りの
  候補にだけ元の位置を使う。Wasm ではインポート用の式の開始位置を省く。
- [引数の制約収集](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/immediate_rows.rs)
  では、単独の項に効果行が必要かを判定するために開いた子を、通常の制約収集でも使う。
  再び同じ子を開くのを省き、効果行の確保、式の位置の記録、演算子列の処理は従来の手順を使う。
  レコードになり得る波括弧、環境を導入する `with`、CPS 用に演算子列を保持する場合、
  エディタの選択中はこの処理を通さない。個々の変更の効果は独立に計測していない。

## Lean で扱った範囲

[ReadProjection](../../../lean/Yulang/ReadProjection.lean) に二つの補題を追加した。

- `token_at_exact` は同じ起点の空でない別々の出現の範囲が重ならないとき、対象範囲の任意の
  1 バイトを含む出現を探すと元の出現が得られることを述べる。異なる木で同じバイト位置を使える。
- `deferred_indexed_scan` は、元の入力を位置付きの要約にした有効な索引があり、
  選択された通常の名前に付けたキーから元の出現を復元できると仮定する。このとき深さと
  束縛条件で選んでから復元した結果が、直接走査した読み取り列、再帰・修飾の印と付随情報に一致する。

Rust の `Walk` や Rowan の探索自体が仮定を満たすこと、リンク処理で走査の起点を代用できること、
ソース全体の型安全性はこれらの補題の対象外である。

## 測り方

- Linux x86_64、WSL2、Core i7-12700、Rust 1.100.1、`yu-core` の `syntax` 機能、
  release、mimalloc、ディスクキャッシュ無効。時間計測の二つのワーカーを論理 CPU 10 に固定し、
  先に実行する側を交代した。最初の候補は予熱 1 組、計測 3 組。初回の計測でばらつきが
  大きかったので、最終候補は予熱 1 組、計測 5 組。`sample=0` は集計から除いた。
  同じホストで他の作業が動いており、候補間や前回との生の時間の差は比較に使わない。
- [43 入力](../2027-01-01-inference-cold/paths.sh)は例 26、スクリプト 4、生成 13。
  計測対象は `check_at` と結果の破棄。構文解析やリンクを含み、ファイルの読み込み、
  `Prelude::standard()`、スレッドの開始と終了は含まない。再検査は同じスレッドで 20 群を実行し、
  各群の合計を反復数で割ってから一巡分に合算した。初回は大きい 3 例それぞれに新しいスレッドを作る。
  [別枠 4 入力](../2027-01-01-inference-reuse/prepare.py)の `small` と `wide` は幅の異なる積、
  `weak` は 1,024 個の部分適用を公開する宣言、`fields` は多数のフィールド参照を含む。
- 割り当ては別プロセスで各版 43 入力を一巡し、割り当てと再割り当てを各 1 回と数えた。
  要求バイト数には再割り当て後の全サイズを含める。`live_delta` は初期値からの生存バイト差。
  ピークと RSS は計測していない。233 回に一度、最大 24 フレームの標本を採取して `nm` の
  シンボルで分類した。インライン化の影響があるため呼び出し元は目安である。
- 割り当て 3 プロセス、時間比較 2 回各 2 プロセスの計 7 プロセスで、
  [実時間](times.txt)は計 173.874 秒。ビルドと正しさの照合は別に実施した。
  時間比較中は自分のテストと Lean ビルドを一時停止し、他の作業には干渉していない。

### 再現

ルートで先頭 4 行を実行すると、保存した測定値から全群の中央値と範囲を再集計できる。
最後の行は[再現スクリプト](reproduce.sh)である。CPU 10 が使えない場合は
`CPU` に別の利用可能な論理 CPU 番号を指定する。実測時は専用のビルド先を再利用した。
再現スクリプトは各版のソースとビルド先を一時ディレクトリ内に作り直し、終了時に削除する。
シェルの構文、参照する各版の存在、生成するワーカーのソースと入力、保存した測定値の
再集計を検査した。スクリプト全体を使った再計測は行っていない。

```bash
W=notes/verification/2027-01-01-inference-sites
R=notes/verification/2027-01-01-inference-reuse
python3 -B "$R/summary.py" "$W/trial.jsonl"
python3 -B "$R/summary.py" "$W/final.jsonl"
CPU=10 bash "$W/reproduce.sh"
```

## 正しさの照合

基準と最終候補で通常の型検査 43 入力、公開型を含む検査 50 回（別枠 4 入力と
再掲 3 例を含む）の出力がそれぞれ一致した。生成した 11,712 件でも、検査結果、
警告、公開型、診断と位置、Script 実行、CPS コンパイルと実行の記録が変更前後でバイト単位で一致した。

| 入力 | 総数 | 拒否 | 出力一致 | 中断一致 | CPS 対象外 | 両版にある実行差 |
|---|---:|---:|---:|---:|---:|---:|
| [既存の生成入力](differential.txt) | 11,003 | 5,804 | 5,178 | 12 | 8 | 1 |
| [前回の局所関数と引数](extra.txt) | 395 | 171 | 224 | 0 | 0 | 0 |
| [今回の読み取り位置](sites.txt) | 314 | 167 | 147 | 0 | 0 | 0 |

- [今回追加した入力](cases.py)は既定引数、先行する束縛、同名の局所関数やラムダ、
  Unicode の名前、パスの失敗、先行空白、最大 100 回繰り返す読み取りを含む。
  この 314 件は最初の候補でも基準と一致した。
- `receiver0647.yu` では Script は `1` と改行を出し、CPS は同じ出力の後に
  `Err(Invalid)` となる。これは基準から変わらず、今回修正していない。
- Rust のテストでは同じバイト位置を持つ別の木、同じ綴りの複数の出現、
  先行空白、幅ゼロの回復トークン、編集可能な木で Rowan のカーソルと比較した。
  入れ子の宣言では全位置を直接読む方法と区間から復元する方法を比較した。
  `immediate_rows` の比較では、従来の引数検査をテストから明示的に選べるようにした。

## 回帰検査

最初の候補では、テスト内で直接作った `Event` の引数が旧型のままでコンパイルに失敗した。
そのトークンを `Reference::Exact` で包み、期待値を変えずに対象の 27 件が通った。

最終候補では整形、依存グラフ、ワークスペースと Wasm 向けのコンパイル検査が通った。
`Priced` と `letter` の未使用警告が残る。統合テストのビルド中に一度中断したため、
同じビルド先で統合テストから再開した。結果は以下の通り。

| 対象 | 成功 | 失敗 | 無視 |
|---|---:|---:|---:|
| `yu-core` の `::syntax::` | 1,174 | 0 | 17 |
| 統合テスト 27 本 | 2,343 | 0 | 1 |
| `cli_cps` の `linked::` | 27 | 0 | 0 |

全パッケージの全テスト、Wasm の実行、CLI 起動時間、制約ソルバー単独の時間は対象外。

```bash
# 専用の CARGO_TARGET_DIR を設定してルートから実行する。
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 RUST_MIN_STACK=33554432
ulimit -s 32768
unset YUAMI_CACHE YULANG_CACHE YUAMI_WIDE_PROBE YUAMI_WORKLOAD
# 最初の候補
cargo test --locked -j3 --lib -p yu-core --features syntax -- \
  ::bindings::dependencies:: ::bindings::declaration:: ::rows::frontier:: \
  ::rows::imported:: ::edit_tests::sharing:: --test-threads=2
# 最終候補
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace -j3
cargo check --locked -p yu-core --lib --target wasm32-unknown-unknown --features syntax -j3
cargo test --locked -j3 --lib -p yu-core --features syntax -- ::syntax:: --test-threads=3
cargo test --locked -j2 --features syntax -p yu-core --no-fail-fast \
  --test script_rows --test script_lists --test script_methods --test script_order \
  --test script_casts --test script_poly --test script_arrays --test script_weak \
  --test script_shape_diagnostics --test script_apply --test script_patterns \
  --test script_handlers --test scalar_choice_bindings --test tuple_choice_bindings \
  --test reference_member_selection --test cli_realms --test script_choice \
  --test role_demand --test role_receiver_constructors --test role_receiver_patterns \
  --test script_operation_callbacks --test script_reference_annotations \
  --test union_roles --test script_incremental --test script_modules \
  --test script_rule --test script_bind -- --test-threads=3
cargo test --locked -j2 --features syntax -p yu-core --test cli_cps -- linked:: --test-threads=2
```

Lean 4.35.0 の最初のビルドは 1,190 秒の上限で中断し、同じビルド先で再開した。
既定のビルド（3,109 ジョブ）が通った。`ReadProjection.token_at_exact` と
`ReadProjection.deferred_indexed_scan` の依存公理は、いずれも `propext`、
`Classical.choice`、`Quot.sound` の 3 つだった。
`--trust=0` で Yulang の 175,559 宣言、SpecExamples の 41 宣言が公理の許可リストの監査を通った。
[CI の実行例](../../../.github/workflows/lean.yml) 24 件も通った。

```bash
cd lean
export LEAN_NUM_THREADS=8
taskset -c 0-7,12-19 lake build --wfail
lake env lean --trust=0 Audit.lean
sed -n 's/^ *lake env lean --trust=0 --run \(Run[A-Za-z0-9]*\.lean\)$/\1/p' ../.github/workflows/lean.yml |
  while read -r example; do
    timeout 75s lake env lean --trust=0 --run "$example" || exit 1
  done
```
