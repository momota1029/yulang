# 積の操作と再帰群を扱う保証

最初に [Assurance.lean](Yulang/Assurance.lean) を開く。
[設計文書 §6](../notes/design/2026-12-15-unified-inference.md#6-健全性の目標と照合)
のうち、名前と依存先が確定した再帰群、辞書の要求を伴う呼び出し、積を受け渡す操作を対象にする。
宣言の読み込みから Rust VM までを含む Yulang 全体には未証明の部分がある。

## 1　何を保証するか

`Assurance.sound` の引数を四つの条件に分けて読む。

| 条件 | 意味 | 定義 |
|---|---|---|
| `ValidDecls` | 核の宣言と関連型の整合性。辞書の構造的減少と重なりの制約は宣言のデータにも含む | [DictionaryParameters](Yulang/DictionaryParameters.lean) |
| `compile … = some out` | 積の変換、全実装の準備、利用側の推論が成功する | [ProductOperations](Yulang/ProductOperations.lean) |
| `Instance … σ c` | 任意の具体化 `σ` で、結果と到達する要求の公開制約を満たす。`c` は値型と符号付き行の対 | [QualifiedExecution](Yulang/QualifiedExecution.lean)、[DictionaryLink](Yulang/DictionaryLink.lean) |
| `EnvRel … σ env` | 自由変数の実行時の値や計算が静的環境と対応する | [RecursiveExecution](Yulang/RecursiveExecution.lean) |

結論の `SafePrefix.client` は、同じソースの評価と推論が作ったコードの評価が、
辞書の共有相手 `other` と再帰展開の深さ `k` をどう選んでも一致することを含む。
リンク失敗と再帰展開の打ち切りを区別する。リンクの結果について `some` を証明し、
打ち切りはその中の計算木の葉にだけ許す。観察の深さ `depth` は `k` とは独立で、
量化は結論の中にある。

* 正常な返り値は結果型の要素である。関数では定義域の条件を満たす任意の引数で検査する。
* 要求の操作と符号付き重みは結果行に属し、引数を宣言した形に復号できる。
  正しい型の応答を**どれでも**渡してよく、各継続を残りの深さで検査する。
* `SafePrefix.methods` は到達する全辞書について元の本体、リンクした実行、観察を結ぶ。
  `.declarations` は未使用も含む全実装について配置の導出を与える。
  未使用の実装本体すべてに解があることまでは示さない。

`Instance` に含まれる [Clause](Yulang/DictionaryLink.lean) は、
可視な宣言の一致と一意性、辞書の実際の出力と行、本体の式制約を検査する。
実行結果、継続の安全性、辞書キャッシュの正しさはここに含めない。
要求列 `Source.requires`、可視性、名義型の解釈は入力である。

## 2　型判断と推論の両方向

[RecursiveJudgment](Yulang/RecursiveJudgment.lean) は再帰の内側で単相に縛り、
外側では型族から選択する判断を置く。
[QualifiedJudgment](Yulang/QualifiedJudgment.lean) は実装の配置、到達する辞書の本体、
利用側の判断を組み合わせる。`Assurance.exact_iff` は宣言と環境の整合性の下で、
固定した配置・型・行・具体化について、次の二条件の同値を示す。

1. 推論に成功してその具体化を許す出力が存在する。
2. スキームや実行の成功に依存しない型判断と、その判断に合う環境が存在する。

失敗も含めた比較である。解を持つかどうか一般に決定できるという主張は含まない。
[ProductRecovery](Yulang/ProductRecovery.lean) が成功した出力からソースの配置を取り戻し、
[ProductPreservation](Yulang/ProductPreservation.lean) が操作と継続の実行を対応付ける。

## 3　再帰の展開を増やすとき

[AssuranceLimit](Yulang/AssuranceLimit.lean) の `observations` も同じ四条件を使う。
型に適合する有限応答列を追った先の計算木全体が安全である。

| 対象 | さらに言えること |
|---|---|
| 閉じた利用側 | `closed` が観察の深さごとの一意性と安全性を与える |
| 閉じた供給元から順に作った環境、または一階の型付きデータから始まる環境 | `linked` が供給元と利用側の二つの展開回数を独立に増やせることを示す。高階の値も受け渡せる |
| 任意のホスト関数を含む環境 | 各展開での安全性は保つ。展開をまたぐ一致には、打ち切りを埋める順序を保存する `ExtEnv` が別途必要 |

[ObservationLimit](Yulang/ObservationLimit.lean) で一度確定した要求の重み・引数、
データの値は以後の展開で変わらない。関数は適用後の計算で比較する。
`Behavior.apply` と `Behavior.adaptive` は、関数の再利用と応答ごとに深くする観察を扱う。
全ての展開で打ち切られる経路を許す。有限時点での非停止判定には使えない。
[ProviderLink](Yulang/ProviderLink.lean) と [ProviderReplies](Yulang/ProviderReplies.lean) は
検査済みの供給元、実際に値を返した純粋な応答関数を使う。
[ExternalCut](Yulang/ExternalCut.lean) には、型は合うが打ち切りを検出するホスト関数により、
同じ応答を渡しても真偽値が交互に変わる反例がある。

## 4　速い計算が同じ解を返す理由

[AssuranceOptimization](Yulang/AssuranceOptimization.lean) で `build` と `compile` を比較する。
`algorithm` は失敗と成功したコードの一致、`instance_iff` は圧縮前後で全具体化の一致、
`resources` は実装の重複除去と局所変数の個数の上界を与える。
`optimized_iff` と `optimized` で型判断と安全性に戻る。

[SCC の接続](Yulang/AssuranceProjection.lean) では元のグラフを頂点ごとに探索する
`Input.reference` を基準にする。縮約して必要な出力だけ調べる `Input.solve` と、
外部で作った配列の検査を区別する。

| 段階 | 中心となる主張 |
|---|---|
| 依存順の構成 | [Kosaraju.schedule](Yulang/SccKosaraju.lean) が範囲内の任意のグラフで成立 |
| 成分の縮約 | [Sweep.certified](Yulang/SccSweepCorrect.lean) が空成分の除去、一つの出口への転送、入力を持つ成分の保持を保証 |
| 正規化 | [hybrid_eq](Yulang/SccHybrid.lean) が転置と密な行のビット集合の併用を同一の配列に戻す |
| 読出し | [Ports.onDemand_eq](Yulang/SccRegionRead.lean) が入力の同一性と順序を保存。[Region.scalar_eq](Yulang/SccScalarRead.lean) が登録 ID と数値の下限を照合 |
| 後で名前を付ける演算 | [Region.deferred](Yulang/SccSources.lean) の予約が必要。`(x, x+x)` の両成分が現在同じ型でも、後者の依存元を前者へ戻してはならない |
| 型判断と実行 | `solve_iff`、`solved`、`replayed` が両グラフの読出しを同じ具体化の消費側に渡す |

`V` 頂点、`S` 入力、重複込みで `E` 辺のとき、`hybrid_bound` の数える走査は
`14V + S + 11E` 以下である。数えるのは二つの探索、成分処理、正規化の各定義で
明記した訪問である。転置の割当てやオフセット計算、ハッシュ衝突、個別の読出し、
辞書探索、全ソースの推論時間はこの式の外にある。
元の制約をグラフにし、読出しを具体化へ組み込む関数 `fill` は明示的な境界である。

## 5　Rust でどこを検査するか

* [行と値の縮約](../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/project/sweep.rs) では
  [RustSweep](Yulang/RustSweep.lean) の条件分岐を生成し、[RunRustSweep](RunRustSweep.lean) でバイト列を検査する。
  [SccKernel](Yulang/SccKernel.lean) は計測した配列を検査する。正しい代表は一意とは限らない。
  [SccMeasuredRead](Yulang/SccMeasuredRead.lean) は、元の頂点、縮約先、公開する名前と
  数値などの下限を読出しの時点で受け取り、`Measured.values` と `Measured.rows` で
  縮約前の到達性と Rust の答えを照合する。登録を作る処理や操作ごとの転送は別途検査が要る。
* [DispatchKernel.guarantee](Yulang/DispatchKernel.lean) は復号した任意の要求とスタックから、
  一番内側で選べる最初の腕、または外への転送を一回の探索で決める。
  [TransferAudit](Yulang/TransferAudit.lean) は許可表と各転送、
  [MeasuredRequest](Yulang/MeasuredRequest.lean) は実際の探索を検査する。
  訪問したフレームと比較した腕の数を評価する。マスク処理と保存の時間は別である。
* [ResumerRegisters](Yulang/ResumerRegisters.lean) で保存域の重なりを扱う。
  [DeferredRegisters.multishot](Yulang/DeferredRegisters.lean) は一つの連続した保存域で、
  変更する位置の元の値だけを控え、必要になったときに全体を保存する方式を扱う。
  任意の書込み、全体の保存、再開の列で、最初に全体を保存する方式と最終レジスタおよび
  分岐の巻き戻しに渡す復元書込みが一致する。Rust の全書込みの捕捉とハッシュ表の実装は対象外。
  [Reinstallation](Yulang/Reinstallation.lean) は任意の後続書込みを許し、
  同じ引数の保存をガードの再試行と値の腕に使えることを示す。
  素の継続で腕の保存を省く場合には、他の書込みがその領域を変更しないことが要る。

## 6　この定理の境界

以下は `Assurance.sound` 単独の境界である。実行の一歩、関数を渡す操作、
回復不能な終了については [Certified.verified](ASSURANCE.md) も参照。

宣言を読み込んで要求と可視性を決める全変換、一般の role 解決と関連型・行の飽和、
任意の操作ローカルな量化と高階 payload、回復不能な異常終了、
無限に続く実際の VM と展開の対応、Rust の制約生成・具体化・命令列・観測の抽出が残る。
[ProductAlternatives](Yulang/ProductAlternatives.lean) と [ProductClosures](Yulang/ProductClosures.lean)
はタグ付きの有限分岐と、有限の本体を一階の捕捉データで選ぶ範囲を扱う。
[GeneralNominalSaturationSearch](Yulang/GeneralNominalSaturationSearch.lean) は
検査に成功した有限の基底について停止と安定状態の存在を示す。
候補表を作れない場合は未判定であり、[抽象的な循環例](Yulang/GeneralNominalSaturationCycle.lean)
が実際のソースから生成されるかは未確認である。

## 検査

`lean/` で次を実行する。最初の二行は統合定理と依存先の検査、後の二行は
実際の判定表と Rust の計測値の照合である。追加例の入口は [check-visibility.sh](check-visibility.sh) を参照。

```sh
lake build --wfail
lake env lean --trust=0 Audit.lean
lake env lean --trust=0 --run RunRustSweep.lean
./check-visibility.sh
```
