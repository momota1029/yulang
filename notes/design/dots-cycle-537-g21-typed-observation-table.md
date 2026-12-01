# C537: 混在 nominal の型付き観測列と、局所完全グラフの境界

C536 の full source compiler、旧 C519 未読境界、既存の inline 読取りを維持する。I-93 の equal-type K2 を考えるとき、型の等しさに必要な全子と、候補が実際に開く子を分ける。

1. 元の lower raw frontier と同じ State/Request/候補/引数の native origin を使い、各 ordinal に宣言 kind・変性、実上下 endpoint、元 query と同じ位置の raw 式を一列に保持する。binder や unused を全子の列から落とさない。貼った kind は位置の情報であって、raw 変数がその型・行の意味を持つ証明ではない。
2. 独立な判断は C536 の exact raw frontier と、各 ordinal での `ExactTaggedSlot536` および二つの実子 lookup。任意の State/Request/tape に対して、data-only の読取りが通る iff、各元 slot の判断が順番どおり揃う。候補訪問は別の射影（実 scalar query のみ）。未読は false sign でない。
3. graph はまず明示された値型・効果行の別々の address を必要とする。単なる raw 自然数一致、same shape／同じモデルでの値の一致を、有限の領域や edge equality と同一視しない。確実に読める葉だけを別断片として試し、全子未確認のまま閉じた quotient としない。
4. 回帰: C536 の四位置に全 tag/式が残り、binder の三位置には rigid visit なし。kind/arity/順序/他 owner の誤入力と、元 raw Bool の Int への偽照合を不許可。確かな観測座標があっても、旧 C519 の診断や出力との優先関係は変えない。
