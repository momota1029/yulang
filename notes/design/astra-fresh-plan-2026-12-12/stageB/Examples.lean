import Flatten

/-!
# 発行形の手書き回帰例

式の発行器を経由せず、計画 §2 のスロットを直接記述する。
真偽とは独立に各例が発行形であることも検査する。
-/
namespace StageB.Examples
open Yulang.Goal

/-- $h = λx.\,x\,x$ の一出現。順に引数の生成読出し、関数位置、
適用の入力と出力、本体、λ の結果を指定する。 -/
def hRows {n : Nat} (j f i r b z : Fin n) : List (Bound (Fin n)) :=
  [ .subtype (.param j) (.param f),
    .subtype (.param f) (.arrow (.param i) (.param r)),
    .subtype (.param r) (.param b),
    .subtype (.arrow (.inter (.param j) (.inter (.param i) .any)) (.param b)) (.param z) ]

/-- 自己適用を本体とする関数。 -/
def h : Scheme := ⟨6, hRows 0 1 2 3 4 5, .param 5⟩

/-- $h\,h$ の降下に必要な行。生成時の中継点を省き、結果の上界を any にした。
左右の (関数読出し, 入力, λ の結果) は (0,1,2), (3,4,5)。6 は外側の入力。 -/
def hh : Scheme := ⟨7,
  [ .subtype (.param 0) (.arrow (.param 1) .any),
    .subtype (.arrow (.inter (.param 0) (.param 1)) .any) (.param 2),
    .subtype (.param 3) (.arrow (.param 4) .any),
    .subtype (.arrow (.inter (.param 3) (.param 4)) .any) (.param 5),
    .subtype (.param 2) (.arrow (.param 6) .any),
    .accepts (.param 5) (.param 6) ], .any⟩

private def field (x : Ty (Fin 1) .producer) : Ty (Fin 1) .producer :=
  .record (.cons 2 x .nil)

/-- ラベル 2 の二段鎖を下界に入れ、同じ欄を通って結果に戻す。 -/
def cycle (endTy : Ty (Fin 1) .producer) : Scheme := ⟨1,
  [ .subtype (field (field endTy)) (.param 0),
    .subtype (.param 0) (field (.param 0)) ], .param 0⟩

/-- 同じラベルの二つ目の bool は隠れる。 -/
def duplicate (expected : Ty (Fin 1) .producer) : Scheme := ⟨1,
  [ .subtype (.record (.cons 2 .int (.cons 2 .bool .nil))) (.param 0),
    .subtype (.param 0) (field expected) ], .param 0⟩

example : EmittedShape h := by
  simp [EmittedShape,h,hRows,view,Row.check,parts,simple]
example : EmittedShape hh := by
  simp [EmittedShape,hh,view,Row.check,parts,simple]
example : EmittedShape (cycle .never) := by decide
example : EmittedShape (cycle .any) := by decide
example : EmittedShape (duplicate .int) := by decide
example : EmittedShape (duplicate .bool) := by decide

-- 行の右辺の和、欄の奥の交差、結果がスロットでない交差入力は発行形の外。
example : ¬ EmittedShape ⟨0, [.subtype .any (.union .int .bool)], .unit⟩ := by decide
example : ¬ EmittedShape ⟨0,
    [.accepts .never (.record (.cons 0 (.inter .int .bool) .nil))], .unit⟩ := by decide
example : ¬ EmittedShape ⟨0,
    [.subtype (.arrow (.inter .int .bool) .unit) .any], .unit⟩ := by decide

/-- info: true -/
#guard_msgs in
#eval decideScheme h

-- 固定根の衝突ではなく、飽和後の探索で拒否される。
/-- info: true -/
#guard_msgs in
#eval (StageA.saturate (flatten (lower hh))).isSome

/-- info: false -/
#guard_msgs in
#eval decideScheme hh

/-- info: true -/
#guard_msgs in
#eval decideScheme (cycle .never)

/-- info: false -/
#guard_msgs in
#eval decideScheme (cycle .any)

/-- info: true -/
#guard_msgs in
#eval decideScheme (duplicate .int)

/-- info: false -/
#guard_msgs in
#eval decideScheme (duplicate .bool)

end StageB.Examples
