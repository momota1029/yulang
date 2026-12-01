import Yulang.GeneralDeclarativeI65I74G21FullTypedObservation537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonRoleOutermostResolver (All₂)
open CommonDeclaredNominalInspection (Kind)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)

inductive TypedLogicalPlace537 where
  | value : Nat → TypedLogicalPlace537
  | effectRow : Nat → TypedLogicalPlace537
  deriving DecidableEq

def ExactDirectLogicalOperand537 (o : ObservedOperand537) : TypedLogicalPlace537 → Prop
  | .value x =>
      o.typed.parameter.kind = .value ∧
      o.typed.lowerArg = .inl (.point (.ordinary (.var x))) ∧ o.carrier = .variable x
  | .effectRow x =>
      o.typed.parameter.kind = .row ∧
      o.typed.lowerArg = .inr (.point (.var x)) ∧ o.carrier = .variable x

/-- Read only a written direct lower reference. An untyped raw name
does not license a value read in the other channel. -/
def readDirectLogicalOperand537 (o : ObservedOperand537) : Option TypedLogicalPlace537 :=
  match o.typed.parameter.kind,o.typed.lowerArg,o.carrier with
  | .value,.inl (.point (.ordinary (.var x))),.variable y =>
    if x = y then some (.value x) else none
  | .row,.inr (.point (.var x)),.variable y =>
    if x = y then some (.effectRow x) else none
  | _,_,_ => none

theorem direct_qualified_operand_is_exactly_the_written_lower_reference537 {o target} :
    readDirectLogicalOperand537 o = some target ↔ ExactDirectLogicalOperand537 o target := by
  constructor
  · intro ran
    unfold readDirectLogicalOperand537 at ran
    split at ran
    · rename_i x y k left raw
      split at ran
      · rename_i same
        subst y
        cases Option.some.inj ran
        exact ⟨k,left,raw⟩
      · cases ran
    · rename_i x y k left raw
      split at ran
      · rename_i same
        subst y
        cases Option.some.inj ran
        exact ⟨k,left,raw⟩
      · cases ran
    · cases ran
  · cases target with
    | value x =>
      rintro ⟨k,left,raw⟩
      simp [readDirectLogicalOperand537,k,left,raw]
    | effectRow x =>
      rintro ⟨k,left,raw⟩
      simp [readDirectLogicalOperand537,k,left,raw]

theorem matching_raw_names_cannot_change_the_typed_namespace537
    {o r : ObservedOperand537} {name : Nat}
    (valRead : readDirectLogicalOperand537 o = some (.value name))
    (effRead : readDirectLogicalOperand537 r = some (.effectRow name)) :
    o.carrier = r.carrier ∧ o.typed.parameter.kind ≠ r.typed.parameter.kind ∧
      TypedLogicalPlace537.value name ≠ .effectRow name := by
  obtain ⟨a,_,b⟩ := direct_qualified_operand_is_exactly_the_written_lower_reference537.mp valRead
  obtain ⟨c,_,d⟩ := direct_qualified_operand_is_exactly_the_written_lower_reference537.mp effRead
  exact ⟨b.trans d.symm, by rw [a,c]; decide,by intro h; cases h⟩

def pickRigidOperand537 (o : ObservedOperand537) : Option (Nat × Inference.Base) :=
  match o.typed.parameter.kind, o.query with
  | .value,.primitive (.scalar b) [] => some (o.typed.ordinal,b)
  | _,_ => none

def properTypedOperands537 (o : FullNativeObservation537) : List (Nat × Inference.Base) :=
  o.args.filterMap pickRigidOperand537

theorem rigid_output_iff_authored_value_query_at_identity537 {input i base} :
    (i,base) ∈ properTypedOperands537 input ↔
      ∃ row ∈ input.args, row.typed.ordinal = i ∧ row.typed.parameter.kind = .value ∧
        row.query = .primitive (.scalar base) [] := by
  rw [properTypedOperands537,List.mem_filterMap]
  constructor
  · rintro ⟨r,member,yes⟩
    unfold pickRigidOperand537 at yes
    split at yes
    · rename_i b kind eq
      have v := Prod.mk.inj (Option.some.inj yes)
      exact ⟨r,member,v.1,kind,eq.trans (congrArg (fun z => Expr.primitive (.scalar z) []) v.2)⟩
    · cases yes
  · rintro ⟨r,member,iEq,kind,eq⟩
    exact ⟨r,member,by simp [pickRigidOperand537,kind,eq,iEq]⟩

end Yulang.G21OriginalKind535
