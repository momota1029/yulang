import Fresh.EffectMethodChain

/-! Count nodes in handler code, including guard and dispatch tables.
    This layer is shared by method bodies and recursive programs. -/
namespace Fresh.Interval.UnionFlow
namespace Action
variable {n : Nat}
open Fresh.Effect.Branch

mutual
  def nodes : Term n → Nat
    | .bind x y => 1 + nodes x + nodes y
    | .tagged _ x | .isZero x => 1 + nodes x
    | .casesOf x t => 1 + nodes x + values t
    | .handle x _ _ os vs => 1 + nodes x + operations os + values vs
    | _ => 1

  def values : ValueArms n → Nat
    | .nil => 0
    | .cons _ b g t => 1 + nodes b + test g + values t

  def operations : OpArms n → Nat
    | .nil => 0
    | .cons _ _ b g t => 1 + nodes b + test g + operations t

  def test : Option (Term n) → Nat
    | none => 0
    | some g => nodes g
end

mutual
  def instructions : Machine.Instr n → Nat
    | .seq x y => 1 + instructions x + instructions y
    | .tag _ x | .zero x => 1 + instructions x
    | .cases x t => 1 + instructions x + table t
    | .install x os vs => 1 + instructions x + table os + table vs
    | _ => 1

  def table : Machine.Table n → Nat
    | .nil => 0
    | .cons _ _ b g t => 1 + instructions b + guardSize g + table t

  def guardSize : Option (Machine.Instr n) → Nat
    | none => 0
    | some g => instructions g
end

open Fresh.Effect.Branch.Machine in
theorem emitted_nodes (x : Term n) : instructions (Machine.emit x) = nodes x := by
  refine Term.rec
    (motive_1 := fun e => instructions (Machine.emit e) = nodes e)
    (motive_2 := fun as => table (emitValues as) = values as)
    (motive_3 := fun as => ∀ z, table (emitOps z as) = operations as)
    (motive_4 := fun g => guardSize (emitTest g) = test g)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x <;>
    intros <;> simp only [Machine.emit,emitValues,emitOps,emitTest,nodes,operations,
      values,test,instructions,table,guardSize, *]

end Action
end Fresh.Interval.UnionFlow
