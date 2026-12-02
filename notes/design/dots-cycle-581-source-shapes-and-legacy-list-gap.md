# C581: 分類の独立確認と旧コンパイラの list 境界

## 非退化の実入力

- seed: 元 S1/S2/S3 の同一実行に、一件の元 where receipt が残る。親は標準 list の型引数一個、値は owner 0 の seed::one（型引数空）。出所を表す独立な WrittenTypeClass が両方にあり、実 Eq row 0 は receiver 42、実 Eq row 1 は同じ item 43。固定 C581 を仮定せず、その局所の事実を再生した。
- loop: 実 S1/S2/S3 に、seed と同じ位置を指す where receipt と同じ標準 list 型が残る。しかし exact な recursive operand の enum reader は none。数値 slot が同じことでは enum の権威にならない。loop の実頭が無いと決めたわけではなく、enum として読めないことだけ。
- 候補: 任意の元 impl ordinal について、exact S3 の同じ ordinal に、元の named enum owner か標準 list と元 binder key を持つ head がある。元 where の親なら同じ registry 順序・同じ where span の list head と、コピーされてなお未分類の static 型引数行が揃う。選出や充足判定は行わない。二つの候補の同じ head や同じ子 path を理由に一方を消さない。

## 旧 loader への接続は別

1. 元の型/位置の一覧は候補の head の型名と arity を正当化するが、C456 の旧 compiler へ渡す動的な interpretation にはならない。
2. §6.3・§6.5 で標準 list の要素は不変。C456 の旧 legacy path が無いときの単項 fallback は、宣言 graph と runtime の両方で共変 parameter を要求する。不変 parameter がどちらかに正しく入った場合の拒否は形式的な条件付き定理。空 modes に共変を足して通す回避策は採らない。
3. 後続の一案は、書かれた named enum の空の型引数と標準 list の不変引数を別々に解釈し、旧 invariant の**別経路**の適用条件を検証すること。もう一案は、元 source type を入力とする普通の head reader を追加すること。前者は現行正本と旧型表の保存・排他性が独立に証明できる場合に限る。いずれも未実装で、選出、C561、再帰の独立求解、K2 は別段のまま。
