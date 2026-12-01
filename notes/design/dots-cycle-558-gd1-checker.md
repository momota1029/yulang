# I-109 / C558：固定 GD₁ の二つの有限検査器

[C557 の固定目標](dots-cycle-557-gd1-fixed-goal.md)を変更しない。C558 は固定から数えて第 2 周。実行可能な正側・負側の Bool 関数から、`fixed_GD1_goal_holds558 : GD1FixedGoal` を与えた。全ソルバへの組み込みや、任意の構文での GD は行っていない。

## 正の証明書

元宣言を ordinal で**オブジェクト全体**まで同じものとして読み、capture support と全 literal where の ordinal 列を照合する。Role の有限 lookup、明示 constructor metadata、type だけの再帰文法、関連出力が無い元 shell を先に独立に調べる。その下で署名、実 arity、where ID の重複、変数の scope、各元 where の Paterson 比較を有限計算で行う。確認できない正証明書を言語の拒否に変えない。

鍵は、書かれた変数・named app に対し、捕捉後に正規化して数える結果が「元の数え上げに、それぞれの捕捉値の完全な正規化済み encoding を代入したもの」と一致すること。書かれた外側の文法だけを制限し、捕捉値には record・variant・join も許す。置換後の任意名の出現数は、元変数ごとの出現数と代入語の出現数の積の有限和。既存のサイズ差の式と合わせ、静的縮小が全 capture の `StableSmaller` を与える。従って有限断片の実 Ready に対する正証明書の存在も、静的照合だけで証明できる。

## 負の証明書

元宣言と元 where の両 ordinal、および写像として使う有限表のキー列を照合する。**同じ元の二列**にその表を代入し、実際の `checkSmaller` が偽であることを確認する。独立な `OriginalBadCapture` と同値。Ready の任意捕捉での縮小と矛盾するので、真の負証明書は Ready でないことを保証する。任意の非 Ready に対する完全な診断とは別である。

専用 Lean 監査には、二つの where、同じ数値 ID の別宣言、位置の入れ替え、support の欠落・重複、暗黙 fallback、arity と scope、静的に縮小するが実 capture によって variant の二腕が同一化する負例を収録した。合成した有限ソースの検査器に対する例で、既存実機の受理結果を変更しない。専用監査 24 件で標準公理のみ。

## 境界

正側で未対応の written record・variant・join、row／lower／upper kind、関連出力、暗黙 handle について全 GD を閉じたとしない。I-108 の invariant の端点分解と、K2 の実グラフ・unused の扱いを変えず、戻り道の量化は未決。G04Entry、元 SourceLedger、G07/G08、G03b には今周着手していない。
