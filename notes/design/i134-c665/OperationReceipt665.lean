import KernelEffectCodec665

namespace Dots.I134.C665
open Yulang.Effects Dots.I134.C664

abbrev SourceOperation := OperationKey FamilyAddress String String
abbrev ShippedOperation := OperationKey (Nat × Nat) Nat Nat

def packOp (op : SourceOperation) : ShippedOperation :=
  ⟨addressCode op.family,originalLabelFormula op.operation,encoded op.arguments⟩

def unpackOp (op : ShippedOperation) : Option SourceOperation := do
  let eff ← unpackEffect op.toEffectKey
  let operation ← decodeLabel op.operation
  return ⟨eff.family,operation,eff.arguments⟩

theorem family_projection_commutes (op : SourceOperation) :
    (packOp op).toEffectKey = packEffect op.toEffectKey := rfl

theorem unpack_pack_operation (op : SourceOperation) :
    unpackOp (packOp op) = some op := by
  unfold unpackOp
  rw [family_projection_commutes,unpack_pack_effect]
  cases op
  simp [packOp,OperationKey.toEffectKey,decodeLabel_of_source]

theorem pack_op_inj : Function.Injective packOp := by
  intro a b h
  have e := congrArg unpackOp h
  simpa only [unpack_pack_operation,Option.some.injEq] using e

def packOpOccurrence (o : Occurrence SourceOperation) : Occurrence ShippedOperation :=
  ⟨packOp o.key,o.barriers⟩

theorem exact_operation_capture (h : List SourceOperation) (o : Occurrence SourceOperation) :
    Capturable (h.map packOp) (packOpOccurrence o) ↔ Capturable h o := by
  unfold Capturable
  change (packOp o.key ∈ h.map packOp ∧ o.barriers = []) ↔
      (o.key ∈ h ∧ o.barriers = [])
  constructor
  · rintro ⟨hm,hs⟩
    obtain ⟨other,h,e⟩ := List.mem_map.mp hm
    exact ⟨pack_op_inj e ▸ h,hs⟩
  · rintro ⟨hm,hs⟩
    exact ⟨List.mem_map.mpr ⟨o.key,hm,rfl⟩,hs⟩

theorem operation_residual_exports (h : List SourceOperation)
    (r : Yulang.Effects.Row SourceOperation) :
    residual (h.map packOp) (r.map packOpOccurrence) =
      (residual h r).map packOpOccurrence := by
  unfold residual
  rw [List.filter_map]
  congr 1
  congr 1
  funext o
  change (!decide (Capturable (h.map packOp) (packOpOccurrence o))) =
    !decide (Capturable h o)
  simp only [exact_operation_capture]

/-- Reporting family membership after a partial operation handler
commutes with transport; do not erase the whole family from one handled
operation unless an independent coverage proof allows it. -/
theorem residual_family_reports_commute (h : List SourceOperation)
    (r : Yulang.Effects.Row SourceOperation) :
    (residual (h.map packOp) (r.map packOpOccurrence)).map
        (fun o => o.key.toEffectKey) =
    ((residual h r).map (fun o => o.key.toEffectKey)).map packEffect := by
  rw [operation_residual_exports]
  simp [List.map_map,Function.comp_def,packOpOccurrence,family_projection_commutes]

#print axioms family_projection_commutes
#print axioms unpack_pack_operation
#print axioms pack_op_inj
#print axioms exact_operation_capture
#print axioms operation_residual_exports
#print axioms residual_family_reports_commute

end Dots.I134.C665
