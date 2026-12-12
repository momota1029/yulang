import StageA.Search

/-!
# 有限木判定の回帰例

[計画](../../PLAN.md) §4・§6 のグラフを直接与える。
各出力は `#guard_msgs` で検査する。
-/
namespace StageA.Examples

/-! ## 欄の循環

節点 0 が $X$、1 が $\{f:X\}$。下界を加えた場合、2 から 3 を経て
4 の端点まで二段の欄をたどる。
-/

private def chain (tip : Label 1) : Input 5 1 where
  fixed i := i.val != 0
  head i := if i = 4 then tip else .record fun _ => true
  atPort i _ := if i = 1 then 0 else if i = 2 then 3 else 4
  edges := [(2,0), (0,1)]

private def unbounded : Input 2 1 where
  fixed i := i.val != 0
  head _ := .record fun _ => true
  atPort _ _ := 0
  edges := [(0,1)]

/-- info: true -/
#guard_msgs in
#eval StageA.decide (chain .bot)

/-- info: false -/
#guard_msgs in
#eval StageA.decide (chain .top)

/-- info: true -/
#guard_msgs in
#eval StageA.decide unbounded

/-! ## 自己適用

左の $d,u,r$ が 0,1,2、右の $D,U,R$ が 3,4,5。
6 は $u → r$、7 は $U → R$、8 は $D → R$。
両側の本体の制約に $8 ≤ d$ を加える。根の衝突はなく、経路の再訪で拒否する。
-/

private def selfApp : Input 9 0 where
  fixed i := i.val >= 6
  head _ := .arr
  atPort i p :=
    if i = 6 then (if p = .input then 1 else 2)
    else if p = .input then (if i = 7 then 4 else 3) else 5
  edges := [(0,6), (0,1), (3,7), (3,4), (8,0)]

/-- info: true -/
#guard_msgs in
#eval (saturate selfApp).isSome

/-- info: false -/
#guard_msgs in
#eval StageA.decide selfApp

-- 入力の反変と出力の共変により (⊤ → ⊥) ≤ (⊥ → ⊤)。
private def arrows : Input 4 0 where
  fixed _ := true
  head i := if i = 2 then .top else if i = 3 then .bot else .arr
  atPort i p := if (i = 0 ↔ p = .input) then 2 else 3
  edges := [(0,1)]

/-- info: true -/
#guard_msgs in
#eval StageA.decide arrows

-- 同じ子状態を入力と出力で共有しても、同一経路内の再訪にはならない。
/-- info: true -/
#guard_msgs in
#eval StageA.decide { arrows with atPort := fun _ _ => 2 }

/-! ## 異なる原子とレコードの幅

原子番号 0 を int、1 を bool とする。レコードの例では節点 0 が $X$、
1 が下界、2 と 3 が片方ずつ欄を要求する上界、4 と 5 が原子。
-/

private def clash : Input 2 0 where
  fixed _ := true
  head i := .atom i.val
  atPort i _ := i
  edges := [(0,1)]

/-- info: false -/
#guard_msgs in
#eval StageA.decide clash

private def records : Input 6 2 where
  fixed i := i.val != 0
  head i :=
    if i = 4 then .atom 0 else if i = 5 then .atom 1
    else .record fun l => i.val == 1 || (i.val == 2 && l.val == 0) || (i.val == 3 && l.val == 1)
  atPort _ p := if p = .field 0 then 4 else 5
  edges := [(1,0), (0,2), (0,3)]

/-- info: true -/
#guard_msgs in
#eval StageA.decide records

-- f しか持たない節点 2 に g を要求する。
/-- info: false -/
#guard_msgs in
#eval StageA.decide { records with edges := [(2,3)] }

-- 下界の f 欄だけを bool に替えると、分解後に bool ≤ int が必要になる。
/-- info: false -/
#guard_msgs in
#eval StageA.decide { records with atPort := fun i p => if i = 1 then 5 else records.atPort i p }

-- 空グラフでは開始すべき経路も制約もない。
/-- info: true -/
#guard_msgs in
#eval StageA.decide (n := 0) (m := 0) ⟨Fin.elim0, Fin.elim0, Fin.elim0, []⟩

end StageA.Examples
