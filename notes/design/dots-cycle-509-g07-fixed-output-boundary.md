# G07 の固定出力境界（C509）

凍結版が偽なのは、受理可能な selected の元判断に未保持の typed RHS
が含まれる一方、意味側は元 target の型まで全 FitsFull で要求するため。
既存の G07Goal は変更しない。まず報告の独立な関係には実選択木の
ordered target rows 又は既存の exact ordinary rows を明示する案を置く。
これは実装・仕様上の新しい拒否ではない。元の若い状態で判定できること
と、その結果の書込み後の状態で意味が成り立つことを分ける。

実際の選択木 t があれば、各ノードの実 request, frame, ordinal, typed
B6 output をそのまま親・子順に materialize できる。その物理行を既存
FullState に追記する操作と、あとで各行が同じモデルで成り立つことを区別
する。追記により前の ordinary 制約は不変。追記後のモデルは、旧モデル
かつ新しい実行書込みを満たすものそのもの。一般にモデル存在を仮定
しない。反例の twin では target=int を持つ既知のモデルが残る。
