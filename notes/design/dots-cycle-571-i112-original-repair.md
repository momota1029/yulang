# C571 / I-112: 元の出所と結果を分ける修理段 (1/3)

旧 G13/G14/G16/G20/G21 と C570 の最終命題は変更しない。新しい `OriginalRepairStage571` を固定し、各節で実入力が全前提を同時に満たすこと、仮に命題が成立すればその入力に実際に適用できることを型で確かめる。検査器の実装と新命題の証明は次周から。

## 選出後のフレーム

共通の `Frame` は元の registry 番地、実可視リストの唯一の宣言、既存の宣言ヘッダ検査、旧 raw root K2 除外を要求する。旧 grouped/head 門や空の出力を要求しない。singleton はこの局所境界での唯一の席であり、複数候補の一般の意味論的選出を新たに証明したものではない。

- **G13**: 実変数 head の binder リストと同じ arity、実フレームの捕捉と最初の元引数の一致を要求。選出側には追加する center 等式を渡さない。出力は元順序の exact 等式と全モデルでの同じ binder の実 center の一致。実例は引数 5 個、binder が `[8,9,8,8,9]`。
- **G14**: 実 record head と、各元出力番地の等式・両端の観測を要求。required、optional、residual の 3 出力を同じ中心から検証し、同じ元状態に適合する二モデルが optional の書込みだけで分かれる実例を適用する。
- **G16**: 同じ `Frame` 境界の実 where source と空でない route 列。実二経路を同じ前状態で与え、順序付きレポートと、元 trace の書込みを一度だけ追加した後の両受取行の適合を要求する。全 eligible route の生成は I-111 側の残り。

## 選出の証拠と結果の検査

`Elected` は実可視位置、元 Event、同じ Event に対応する `SourceTrace`、その木の `Summarizes` を持つ。検査器の正本は `reportOf`。木・順序つき辞書の子・元 trace からの順序つき全 writes が一致する場合に限り受理する。選出側に提供された source trace を信頼する局所境界で、レポート自身の情報から正本を作らない。G20/G21 両方に実子二つ・writes 3 行の同一例を適用し、全消去、順序だけの逆転、判定の子だけの入れ替えを区別する。G20 の元三レベル例にも適用するが、これは旧 invariant 外枠のある比較例で、旧 whole checker の宣言窓の完全な実例ではない。

## G21 の元パターン lowering

`OriginalChild` は可視宣言・引数・下上 origin の四番地を `OriginalKindInput` で復元し、アプリケーションの arity、実 raw child、元両端の子と kind、実宣言の mode を結ぶ。固定した有限 basic/row 関係に対し検査の健全性・完全性と、同じ端点を使った全適合モデルでの意味を要求する。任意の `G21SlotSupply.written` を前提に置かない。実四位置（row、unused 二つ、rigid scalar）を全て適用し、同じ番地・列・端点で scalar の子だけを `app 20 []` から `app 21 []` に置き換えた入力の不成立を示す。

結果認証と四位置の lowering はそれぞれ実入力だが、同じ mixed source の end-to-end とは数えない。旧 whole checker への合成、選出と全 source coverage の生産、I-111 の表面 lowering はまだ残る。signed lane、モデル別/共通一本の K2 の選択、既存 spec・parser に手を入れない。
