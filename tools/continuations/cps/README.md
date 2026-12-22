# 選択的 CPS と継続の再開

## 通常の CLI

通常ビルドの `yulang run` は検査済みのソースを直接
[レジスタ実行器](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program.rs)
へ変換する。リポジトリのルートで実行すると、結果は順に `8182`、`42` になる。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
target/release/yulang run tools/continuations/cps/examples/multi-fold.yu
target/release/yulang run -e 'say (6 * 7)'
```

`CARGO_TARGET_DIR` を設定している場合は `target` をそのディレクトリに置き換える。
`-` で標準入力、`-e` または `--eval` で文字列を渡せる。`--depth N` は再帰の
深さを指定する。省略時は 65,536。閉じたスカラー再帰では初期化の一段と、
末尾呼出しを含む各再帰呼出しの一段を数える。

[実行の入口](../../../crates/yu-core/src/effect/nominal/syntax/script/demand.rs)
は構文解析、名前解決、型と効果の検査を共有する。再帰、リスト、文字列補間、
数値、構造体、単独の数式、効果ハンドラに加え、値と関数の宣言からなる
[モジュール](../../../crates/yu-core/tests/cli_cps/linked.rs)を扱う。
標準ライブラリから読み込んだ関数には、宣言元の非公開の補助関数やメソッドから
参照するものも含め、必要な入口を用意する。たとえば次の二つはともに
`3.0` を出力する。

```sh
target/release/yulang run -e 'use std::stats::*
say: mean [2,3,4]'
target/release/yulang run -e 'use std::stats::methods::*
say: [2,3,4].mean'
```

通常のネイティブ実行では、検査で操作と呼出位置を特定できる場合に
[引数・時計・ファイルの要求](../../../crates/yu-core/tests/cli_cps/host.rs)
も扱う。たとえば次の出力は `[a, b]` になる。

```sh
target/release/yulang run -e 'say (args::get())' -- a b
```

文書の組版、`-o`、`--print-roots`、ネイティブ以外のホスト、
未対応の構文や操作（ネットワーク、`float_rows` など）は従来の Script を使う。
選択は最初の命令を実行する前に終わる。実行途中でエラーになっても、
それまでの出力を保ち、再実行しない。独立な非公開関数の後続検査は
両経路で共通である。

## 直接変換だけを検査する

```sh
cargo build --locked --release -p yu-core --features cps-experiment --bin yulang
target/release/yulang run --experimental-cps --depth 5 -e 'say "abc"'
cargo test --locked -p yu-core --features cps-experiment --test cps_runtime --test cli_cps
```

`--experimental-cps` はソース全体を検査し、対象外の構文を位置付きで報告する。
この指定では通常実行で追加したモジュールの連結やホスト要求を対象に含めない。
出力は実行の成功時にまとめて書く。`--host`、`--print-roots`、`-o`、スクリプト引数と
併用できない。この指定には `cps-experiment` が必要になる。
[設計](../../../notes/design/2026-12-22-cps-runtime.md)、
[CLI 回帰](../../../crates/yu-core/tests/cli_cps.rs)、
[差分検査](../../../crates/yu-core/tests/cps_runtime.rs)を参照。

## 実行時間を比較する

```sh
cargo run --release --locked -p yu-core --features cps-experiment --example cps_compare -- \
  5 tools/continuations/cps/workloads/*.yu
```

[計測器](../../../crates/yu-core/examples/cps_compare.rs) は同じ入力で従来の
Script と新しい実行器を交互に測る。後者が実際に選択されたことも検査する。
コンパイル込みの比較では通常 CLI の宣言分割と後続検査を行う。
両方とも入力ファイルの読み込み、プロセス起動と標準環境の初期化を除く。
引数の先頭は組数。各行は実行単体または
コンパイル込みの 1 回当たりの時間（µs）と倍率を示す。倍率は従来版を
新しい実行器で割った値。各回の出力を照合し、内部カウンターは別の実行で集める。
[通常 CLI の比較記録](../../../notes/verification/2026-12-22-cps-runtime.md) と
[変換費用・実行範囲・初回組版の測定](../../../notes/verification/2026-12-22-startup.md)に
条件と結果を示す。後者には混合数値の差を再現する手順もある。

通常の選択にかかった時間は `--dispatch` で測る。各ファイルに対して
従来の Script を指定した場合と、通常の選択に任せた場合を交互に測り、
実行単体、変換と破棄、変換を含む実行の順で表示する。
`route=Registers` は通常の選択でレジスタ実行器を使ったことを示す。
`route=Fallback` の場合は両方とも Script で実行する。
各回で選択が変わらないことも検査する。プレビュー用のホストで
正常終了する入力に使える。[統計の比較記録](../../../notes/verification/2026-12-22-cps-stats.md)に
別プロセスで起動する場合も含めた再現手順を示す。

```sh
cargo run --release --locked -p yu-core --features cps-experiment --example cps_compare -- \
  --dispatch 3 examples/stats/overview.yu examples/stats/regression.yu
```

対応範囲の照合では `--coverage` にファイルを渡す。各入力をプレビュー用のホストで
従来の Script と通常の選択経路に一度ずつ通し、失敗までに書いたバイト列とエラーの
デバッグ表現（処理段階を含む）を照合する。描画、ルート値、ネイティブでの
副作用は比較しない。各行の分類は実行器を選べたかを表し、実行時に中断した入力も含む。

```sh
cargo run --release --locked -p yu-core --features cps-experiment --example cps_compare -- \
  --coverage examples/[0-9]*.yu examples/playground/*.yu examples/effect-hygiene/*.yu \
  tools/continuations/cps/examples/*.yu tools/continuations/cps/workloads/*.yu
```

変換費用だけを調べるには、組数の前に `--compile` を置く。

```sh
cargo run --release --locked -p yu-core --features cps-experiment --example cps_compare -- \
  --compile 5 examples/16_grouped_file.yu examples/21_streaming_fit.yu
```

通常 CLI の宣言分割、型と表現の検査、実行器の選択、後続検査と生成物の破棄を含む。
実行器の入口で選択を確認して戻るため、スクリプトの入出力は発生しない。
実行内容の照合は別途行う。対象外の入力が従来版に回った場合は計測を中断する。

CSV 読み込みを含む実行単体は `--data` で測る。測定するソースはビルド時に
組み込む [集計](../../../examples/16_grouped_file.yu) と
[ストリーミング回帰](../../../examples/21_streaming_fit.yu) の二つに固定している。
両方の実行像を組み立て、同じファイルを各回で開き直し、出力を照合する。
リポジトリのルートで実行する。任意の CSV を使う場合は組数の後に集計用、
訓練用、検証用の三つのパスを順に指定する。

```sh
cargo run --release --locked -p yu-core --features cps-experiment --example cps_compare -- --data 5
```

## 初期の比較ツールを実行する

以下は小さな式グラフ上で変換方式を比較する独立した実験である。
ソースから作るグラフと、検査済みの [Term](../../../crates/yu-core/src/effect/bytecode.rs)
から作るグラフを、それぞれの参照実装と比較できる。
[既存 VM](../../../crates/yu-core/src/effect/bytecode/machine.rs) との比較も含む。

リポジトリのルートで実行する。依存ライブラリを初めて取得する場合は
`cargo fetch --locked` を先に実行する。`run.sh` はオフラインで `yu-core` をビルドし、
そのライブラリに対して試作をコンパイルする。生成物は `CARGO_TARGET_DIR` に置く。

```sh
rustfmt --edition 2024 --check tools/continuations/cps/main.rs tools/continuations/cps/engine.rs
tools/continuations/cps/run.sh test
tools/continuations/cps/run.sh bench
tools/continuations/cps/run.sh run tools/continuations/cps/examples/escape.yu
tools/continuations/cps/run.sh run tools/continuations/cps/examples/reentry.yu
tools/continuations/cps/run.sh source-bench
tools/continuations/cps/run.sh boundary-bench
tools/continuations/cps/run.sh direct-bench
tools/continuations/cps/run.sh known-bench
tools/continuations/cps/run.sh choice-bench
tools/continuations/cps/run.sh effect-bench
tools/continuations/cps/run.sh multi-bench
```

[差分検査](differential.rs)の比較対象には、未処理の要求が持つ符号付きの保護状態も含む。
[再開の検査](tests.rs)は同じ継続の複数回の使用、異なる呼出側、応答中の再捕捉を扱う。
[保存区間の検査](slice_tests.rs)は私有フレームと共有区間の境目、領域の共有と解放を調べる。
[計測器](measure.rs)は結果を照合し、暖機一回と続く三回の中央値・範囲を出す。
変換時間は含まない。[比較記録](../../../notes/verification/2026-12-21-continuation-slices.md)を参照。

## ソースの検査と実行

`run.sh run FILE.yu` は [標準のフロントエンド](../../../crates/yu-core/src/effect/nominal/syntax/script/cps.rs)
で検査し、同じ構文木から試作用の式のグラフを作る。`cps-experiment` feature を使う。
[実行器](source.rs)は試作の結果と `Script` のメモリ内出力をバイト単位で照合し、
一致したときだけ試作側の出力を返す。[escape.yu](examples/escape.yu) は `701`、`802` の二行になる。
標準の診断と試作の範囲外は、段階とソースのバイト範囲で区別する。

- 対象は閉じたスクリプト。局所的な `act` 宣言、非再帰の単引数関数、`my` 束縛、
  単引数ラムダ、`if`、整数演算と比較、真偽値、修飾した操作、操作の腕一つと任意の通常終了の腕を持つ
  `catch`、末尾に並べたスカラーの `say` を扱う。演算は `+`、`-`、`*`、`<`、`>`、`==`。
- [ソースの式](../../../spec/03-expressions.md)の通常の呼出しは関数と引数を順番に一度ずつ評価する。
  二項演算と同じ復帰フレームで左の値を保持する。式のグラフと演算の注記は一組で
  `Code::from_input` に渡す。グラフ単体を既存 VM に入力することはできない。
- [保護の例](examples/protected.yu)では呼出側のコールバックの要求を内側の腕が捕捉できない。
  保護を付けた呼出しが現在の復帰経路に残っているかを探索中に判定する。
- [呼び返し](examples/reentry.yu)では、関数を引数に渡すたびに境界を逆向きに渡り、
  関数を結果に返すときに元の向きに渡る。[探索](crossing.rs)は呼出しごとに符号を数え、
  対応する呼出しが残っている区間でのみ候補を除く。
  [継続を別の関数に渡す例](examples/forward.yu)も同じ規則で処理する。
- `source-bench` は検査と変換を先に済ませて両実行系を別々に計時する。
  六本をそれぞれ一回暖機し、五回の中央値と範囲を出す。
  [初回の比較](../../../notes/verification/2026-12-21-cps-source.md)、
  [呼び返しと継続の比較](../../../notes/verification/2026-12-21-cps-crossings.md)、
  [ソースの検査](source_tests.rs)、[保護区間の検査](crossing_tests.rs)を参照。

## 保護境界の静的な省略

[呼出し側の解析](elide.rs)は、コールバックが要求し得る操作と、受け取る関数内で
その要求が届き得るハンドラの操作が交わらないとき、新しい保護境界を省く。
[別の操作を扱う例](examples/disjoint.yu)のほか、shallow handler が呼出し前に
必ず外れる [escape.yu](examples/escape.yu) にも適用できる。
呼出し先の性質を特定できない場合や、引数がどの継続か分からない場合は動的な処理を残す。

`boundary-bench` は、同じ式のグラフに `Analysis::Guarded` と `Analysis::Boundaries` を適用し、
変換時間と実行時間を分けて測る。テストでは要求のたびに選ばれた腕と設置番号も照合する。
[検査例](elision_tests.rs)と[計測記録](../../../notes/verification/2026-12-21-cps-elision.md)を参照。

## 高階関数の直接呼出し

[効果と深さの解析](elide/direct.rs)は、既知の関数を経由するコールバックの要求を呼出しごとに代入する。
スカラーを返す呼出しで、関数式・引数式・本体がいずれも中断せず、直接評価の深さが 32 以下と
判定できれば、呼出しからの復帰に Rust のスタックを使う。
[多段の転送](examples/relay.yu)では一つの直接評価区間にまとまる。
[二種類の呼出し](examples/mixed.yu)では同じ本体を直接実行する箇所と、継続を二回再開する箇所がある。
局所変数と引数を直接評価中だけ借用し、クロージャが持ち出すスロットを保存する。

`direct-bench` は境界の省略までの `elided`、直接呼出しを加えた `calls`、
小さい整数を符号付き 64 ビットで渡す `packed` を比較する。
算術が範囲を超えたときは評価済みの引数から多倍長演算に移る。
[差分検査](direct_tests.rs)と[原版を含む比較](../../../notes/verification/2026-12-21-cps-direct.md)を参照。

## 呼出し先の特殊化

[変換器](elide/known.rs)は、直接呼出しと判定した適用のうち、関数と渡すコールバックの
定義を特定できるものを、関数値を受け取らない命令列に変換する。
[relay](examples/relay.yu) のようにコールバックを複数の関数へ転送しても、
[実行器](execute/scalar.rs)は変換済みの命令をたどる。
[variants](examples/variants.yu) では同じ関数の別名が一つの入口を共有し、
異なるコールバックは別の入口を使う。実引数の整数値は実行時に渡す。

この段階までを `known` と呼ぶ。
特殊化は関数ごとに四通りまで試みる。条件式で選ばれた関数や、計算で得た値を捕捉する関数など、
入口を決められないときは `packed` と同じ経路に戻る。
`known-bench` はこの二方式と原版の実行時間、両方式の変換時間を比較する。
[差分検査](known_tests.rs)と[計測記録](../../../notes/verification/2026-12-21-cps-known.md)を参照。

## 再開ごとに呼出し先を決める

`known` に次の処理を加えた段階を `selected` と呼ぶ。[候補表](elide/known/selection.rs)には条件式から到達できる関数と
コールバックの組、対応する命令の入口を適用ごとに最大四組だけ置く。
関数、引数の順に評価し、両方が返った時点で表を一度引く。
[例](examples/selected.yu)では同じ継続を `true` と `false` で再開すると、
それぞれ `inc` と `twice` を八回使う命令列に入る。

[関数と引数の両方が中断する例](examples/both.yu)では、引数を待つフレームに
評価済みの関数と表の番号を残す。再開のたびに、今回返った値で入口を選び直す。
この段階では[要求を送る候補](examples/partial.yu)、実行時の環境が必要な候補、保護境界を伴う値、
継続や表にない組には、評価済みの値と従来の呼出規約を使う。

`choice-bench` は `known`、`selected` と原版を比較する。`cps_selections` は
CPS の復帰先で表に一致した回数を数える。直接評価中の選択は含めない。
[差分検査](selection_tests.rs)と[計測記録](../../../notes/verification/2026-12-21-cps-selected.md)を参照。

## 要求を送れる特殊化と evidence passing

一種類の操作を送れる特殊化までの段階を `effectful` と呼ぶ。
静的に決まるコールバックと条件式で選ぶ候補の両方を扱う。
[候補表](elide/known/selection.rs)では、組ごとに送る可能性がある操作が一種類に定まり、
ハンドラの設置がなく、環境を省ける深さ 32 以内の計算に専用の入口を付ける。
[宛先の解析](route.rs)で、両方の値が戻った後でも分かるハンドラの相対位置か、
探索で飛ばせるフレーム数を入口に渡す。

[実行器](execute/effectful.rs)は要求が起きたときにだけ、保留した演算と必要な値を
実行器のスタックへ移す。[条件付きで要求する例](examples/conditional-send.yu)では、
八回の呼出しのうち三番目で中断し、二度の再開で残りの呼出しをそれぞれ実行する。
[別の呼出側から再開する例](examples/rebind.yu)では、最初の宛先は使い切り、
次の要求を再開した時点の呼出側で解決する。結果は 22 と 44 になる。

`effect-bench` は `selected` と `effectful` の変換・実行時間、原版の実行時間を比較する。
`effect_entries` は要求を送れる入口に入った回数、`effect_sends` はそこで実際に送った回数を数える。
[差分検査](effectful_tests.rs)と[計測記録](../../../notes/verification/2026-12-21-cps-effectful.md)を参照。

## 複数の操作と継続の再捕捉

選択的 CPS のソース変換 `Code::from_input(input, true)` は `multi` を使う。
[候補表](elide/known/selection.rs)の行ごとに、送る可能性のある操作の宛先を並べる。
[二つの操作](examples/multi.yu)では、外側の A が要求を受けた時点で
内側の B が継続に残る。再開後の B には同じ距離で届く。
[再び A を呼ぶ例](examples/alternating.yu)では、前の A を使わず、
今回の呼出側にある A を選んで 148 と 254 を得る。

[保留した演算](execute/effectful/registers.rs)は取り出す順に四件ずつまとめる。
各再開がそれぞれ読取位置を持ち、再捕捉では新しい演算の後ろに未読の部分をつなぐ。
`multi-bench` は `selected`、`effectful`、`multi` と原版を比較する。
`copies` は再開時にスタックへ複製したフレーム数、
`writes` と `reads` は保留した演算の書込みと読取りの件数、
`shared_tails` は再捕捉で残りの列を共有した回数である。
[差分検査](multi_tests.rs)と[計測記録](../../../notes/verification/2026-12-21-cps-multi.md)を参照。

## 比較ツールの呼出規約

1. [変換器](lower.rs)がオペランドの評価を直接返せる区間と、中断し得る区間に分ける。
   後者の復帰先にラベルと必要な環境だけを渡す。通常の `Term` では関数の引数を未評価のまま残す。
2. [宛先の解析](route.rs)が、直近の設置までの相対位置、または必ず通過する段数を求める。
   A しか要求し得ない区間では、A の設置より内側で確実に保存されるフレームが再開後も使える。
   未知の適用、保護境界、共有命令の入口では外側の仮定を捨てる。
3. [実行ループ](execute.rs)は直接評価とラベルへの復帰を切り替える。
   継続を呼ぶときは現在の呼出側で応答を評価する。その間に中断すれば、元の継続へ応答を
   渡す処理も保存対象に入る。
4. [実行時の探索](evidence.rs)は現在の復帰先から腕を選ぶ。捕捉した値は以前の呼出側の
   絶対位置を持たない。[区間の共有](slices.rs)は各呼出側が私有の読取位置を持つ。

| 計測名 | 実行方式 |
| --- | --- |
| `vm` | 既存のバイトコード VM |
| `full`、`full+ev` | 全オペランドに復帰先を用意し、全走査または全操作の索引で探索 |
| `select`、`select+ev` | 選択的 CPS と同じ二種類の探索 |
| `jump`、`jump+ev` | 相対位置を使い、残りを走査または動的な操作だけの索引で探索 |
| `bulk` | `jump` と同じ宛先を使い、連続するフレームをまとめて転送 |
| `slices` | `jump` と同じ宛先を使い、保存区間を読みながら必要なフレームを複製 |
| `adaptive` | 復帰ラベルの要求の要約と保存区間の平均長から、再開ごとに一括転送と共有を選択 |

`bulk` と `slices` は同じプログラムに対して個別に選べる。保存方法の比較はこの二つを使う。
既定の言語仕様は [§5.2–5.4](../../../spec/05-effects.md) に従う。
再帰グループ、効果注釈付きの引数、外部のホスト呼出しやガード付きの腕はソース変換の対象外。
実行回数の制限は試験用で、両実行系の中断予算の一致は要求していない。

## 核

- [CallingEvidence](../../../lean/Yulang/CallingEvidence.lean) は操作に応じて調べるフレームを絞った探索と再設置を扱う。
- [SelectiveCalls](../../../lean/Yulang/SelectiveCalls.lean) は値・要求・ペアの変換に対する観測の一致を扱う。
- [SelectiveEvidence](../../../lean/Yulang/SelectiveEvidence.lean) は既知の形状からの宛先選択を扱う。
- [ContinuationSlices](../../../lean/Yulang/ContinuationSlices.lean) は分割した列からの読取り、捕捉と再接続、相対位置での選択、保存配列の大きさを扱う。
- [SourceCalls](../../../lean/Yulang/SourceCalls.lean) は名前の参照、二つのオペランドの評価順と受渡し、保護区間の候補の絞り込みを扱う。
- [BoundaryElision](../../../lean/Yulang/BoundaryElision.lean) は順次評価と分岐、浅いハンドラの有効区間、他の保護を残した候補選択を扱う。
- [DirectCalls](../../../lean/Yulang/DirectCalls.lean) はコールバックの効果と深さの合成、直接呼出しの判定条件、借用した束縛と保存する値の一致を扱う。
- [KnownCalls](../../../lean/Yulang/KnownCalls.lean) はスカラー計算での呼出し先の特殊化と通常の入口との併用を扱う。
- [SelectedCalls](../../../lean/Yulang/SelectedCalls.lean) は候補表の各行が妥当なとき、再開ごとに異なる値が返っても通常の呼出しと結果が一致することを扱う。
- [EffectfulCalls](../../../lean/Yulang/EffectfulCalls.lean) は要求時の保存順序、呼出地点からの相対位置の補正、再開時に呼出側を入れ替えた探索を扱う。
- [MultiEvidence](../../../lean/Yulang/MultiEvidence.lean) は浅い捕捉で残る宛先、再捕捉時の未読部分の順序、呼出側を替えた後の探索を扱う。
- [Fresh.WordScalar](../../../lean/Fresh/WordScalar.lean) は小さい整数の表現と桁あふれ時の演算を扱う。

Rust の変換器が全ての入力で正しい形状を生成すること、参照カウントによる実装全体との対応は未証明。
