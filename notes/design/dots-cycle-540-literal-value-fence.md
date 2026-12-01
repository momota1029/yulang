# 可視値の完全一致と相互部分型は別

`GeneralDeclarativeWitnessDeclaredState357.Seen` は、同じ保存場所に置かれる Value の tag/name/arguments をリテラルな等号で比較する。`CommonNominalConstraints.compileArgument` が値に出す相互の部分型制約はそれより弱い。実際の full carrier で `int` と `int | int` は両方向に部分型だが、リテラルな型構造は異なる。したがって、同じ場所に両方を書いた値ビューを普通の相互包含に変えるのは不正確。単項の効果行は、相互包含から実際の行等号が出るため、この障害はない。

Lean の定理は実際の full carrier 上の相互部分型とリテラル非等号を示す。可視リストの網羅的コンパイルや K2 声明ではない。
