# I-112 修理 2/3: 元選出と結果・実構文を束ねる

C571 の `OriginalRepairStage571` はそのまま証明する。G13 は実 binder の並びと元の全 fit、G14 は実出力番号と同一モデル、G16 は同じ frame と実 where 木・経路。G20/G21 の結果は一つの正確な順序付き比較器を共用する。G21 の子は元の candidate/argument/left/right の四番地を読み直し、実 child と二つの端点、宣言 kind、独立の basic/row relation を照合する。

## 統合と独立意味

- 結果を後から別に供給させず、受理済みの元 `Elected` から、physical where 子だけを深さ優先にたどる `encodeElectedResult572` を定義する。support の producer proof は報告の子ではない。他の選出や新しい型の比較をしない。凍結済みの `reportOf` と定理で等しい。
- 局所の G21 検査とは別に、正確な scoped 全入力検査を用意する。元可視候補の ordinal は `Elected` から取る。実宣言 head と需要の arity を照合し、全 declared window の並び（非空）を元の宣言から取り、各位置の端点と実 pattern による whole-input と結果を同時に要求する。署名/子/行を落とすことを boolean 受理で隠さない。G20 は既存の全 nested window を同じ election へ載せ直す。G21 の payload チェックを差し替え可能にしない。
- **目標**: 任意の `R,p,Elected R p,K,offered,tape`（G20 は既存の ordinary supply も）について、新 Bool の true と、同じ source trace の正確な tree/verdict/write tape ＋同じ元の宣言順の全 window ＋各 window の独立な nested/原 pattern 条件が同値。選出を決める段はこの検査の外。実言語の候補選出や K2 quantifier を決めない。
- C571 の四位置の実 mixed int 例は旧 named `SourceHead` の値にならない（通常 int の末端を declared deep reader が読めない）。元の例を改造して通ったことにしない。元 report と raw child の各回帰はそのまま使い、もし一つの全検査に届く別例を作る場合は両者を区別する。接続の不足は B4 や言語レベルの拒否と同一視しない。

仕様参照: 型適用の括弧は §4.2、`impl` 本体/可視性は §6.2、preamble の literal where と associated の書式は §6.3、呼出し選択は §6.4・§10.14.2–4。K2 は章6末「確認してほしい点」の **K2**（§6.5 cast ではない）、§4.7b と moded 端点には I-107/I-108 を併記。I-111 の直接再帰は §10.8.2・§10.21、式の list 観測は §10.36 の既存型付け部分も照合する（ここでは正則型を推論していない）。

## 独立な実回帰

第一の全入口例は、一つの実可視候補を完全 tape で選ぶ、三つの kind（使用する共変 row、unused value、unused row）、異なる二つの物理端点、元の型付き書込み一つ、という混合宣言。value 側に構造的な到達位置がないことを宣言 mode と実 K2 グラフで示す。型が未知な root を受理する根拠にはしない。G20 の共変 row と G21 の raw binder/実 literal の両方を同じ election から検査する。

別に G20 の入れ子断片を検査する場合は、元の実 typed endpoints の active value の深さだけを指標にする。任意の fitting model で、実端点比較がその深さを保ち、元 nominal の構造一歩が減らすことを証明する。**extra ordinary edge が無い断片に限定**し、新しい中継区間、存在しない辺、モデル選択、一般の K2 判定を導かない。実 source mode を持つ外側宣言を使って、legacy 外側に対する既存の局所試験とは区別する。
