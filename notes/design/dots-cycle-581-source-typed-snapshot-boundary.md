# C581: 元ソースが与える型分類を、旧 compiler のフラグから分離する

I-111 の案1のうち、実際に literal where を持つ親と、実際に書かれた無引数 enum 値が交わる枝だけを対象にする。C577 の static bundle と C579 の固定命題は変更しない。

## データと独立判断

入口は元 File・call の絶対位置 q・CallAt と SyntaxScope、元 where を指す C579 の Original receipt、および書かれた enum 値の綴り（recursive call とは区別する）。元の enum owner は enum 宣言の絶対位置で、tag は元宣言と call の両方に書かれているもの。型分類の独立判断は、(i) reserved list key の一個の type 引数、(ii) 各実 enum 宣言の source ordinal、名前、tag を伴う空の型引数列、のみ。未登録 key や role/impl の statement は型分類を与えない。分類を旧 invariantNominal や modes に変換しない。

## 固定する命題

「元 File から分類を検索する一つの有限手続きがあり、その答えは任意の key と分類について独立判断と両方向で一致する。同じ手続きについて、任意の実 call と元 where receipt があり item が実 enum の綴りなら、元 S1, S2, S3 実行から元 enum を同じ物理点で読める。返す親 list と enum 行には別々の出所があり、元の二本の Eq row は、それぞれ ordinal 0（親 list）と 1（実 enum）にある」。外からの typed table、resolver の選出、旧 compiler flags、適合モデルは前提にしない。

実行の候補は元 statement 列を absolute key で検索する有限表と、既存の S1/S2/S3・C579 のリーダー。今回は目標を固定し、seed の全前提を同時に示した上で、命題を仮定として**実際に適用して具体的結論を取り出す**。固定した命題自体には証明を付けない（I-109/I-111/I-112）。空の表や成功例の列に対象を置き換えない。

## 境界

- §4.5: payload の無いこの枝の enum 値と元 owner。一般 enum、部分適用、type alias は範囲外。
- §4.6 と §6.3–6.5: list 側は型引数一個と where の同じ位置を保持する。実装の競合を消したり、子を選出したりしない。list の数値 key と実 enum の数値 key は別の出所。
- §10.21: 書かれた recursive call にはこの enum 正例を与えない。片側の bound から再帰型等式に進まない。
- 旧 C456 の ReadPrecheckedHead までの接続には、C580 の条件と独立な表現の一致を示す別の補題が要る。複合 list の旧 application mode、C561/K2/最終合成はこの固定に含めない。K2 のユーザー決定と signed-veto は維持。

## 旧 loader への注意

統合 pin の §6.3 と §6.5 は list 引数を不変としている。旧 compileApply (C456) の unary fallback は宣言された **共変** parameter [cov] と同じ runtime mode の二つを要求する。したがって正しく不変の parameter を入れても、この fallback にはならない。旧 legacyApply が無いとき、graph 側または runtime 側が不変であるだけで fallback が不成立なことを独立に検査する。list を共変と偽装する案は採らない。旧 invariantNominal の経路は別で、旧 table と新しい出所付き分類を結ぶ補題なしに採用しない。

次の段で固定命題を証明する道筋は、(1) key を list と実 source index に分け、index から enum を読む、(2) Items576 の source item 完全性から元 variant owner を取り、Lower578 と Complete580 の元 receipt 定理を同じ tape 上で使う、(3) ordinal 0/1 と同じ point slot を合わせる、の三つ。C581 はこの組合せを証明せず、最初のグラフが C577 の arity 表に一致することだけ確かめる。
