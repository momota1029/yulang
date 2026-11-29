import Yulang.GeneralDeclarativeI65I74MaskedWhereCenter494

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open CommonNominalFullCarrier (Ty Row record mask observeTy Equivalent)
open CommonNominalFullDemand (Observation Environment ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep
  ProducerEq producerEq_iff_probe)
open GeneralDeclarativeRecordReconstruct330 (isField)

def HasWidthNonFieldProfile495 (hidden : List Nat) (tail : Ty) : Prop :=
  ∀ depth rank (env : Environment Row) (probe : Observation Row), ¬ isField probe →
    (ProbeAt Common.rowLe rank env (observeTy depth (mask hidden tail)) probe ↔
      ProbeAt Common.rowLe rank env (observeTy depth .emptyRecord) probe)

private theorem masked_prefix_nonfield495 (hidden : List Nat) (label : Nat) (field tail : Ty)
    (depth rank : Nat) (env : Environment Row) (probe : Observation Row)
    (off : ¬ isField probe) :
    ProbeAt Common.rowLe rank env (observeTy depth (mask hidden (record label field tail))) probe ↔
      ProbeAt Common.rowLe rank env (observeTy depth .emptyRecord) probe := by
  cases rank <;> cases probe <;>
    simp_all [isField,record,mask,observeTy,CommonNominalSyntax.Layer.evalAt,
      ProbeAt,ProbeStep,MaskedProbeStep]

private theorem masked_prefix_required495 (hidden : List Nat) (label query : Nat) (field tail : Ty)
    (member : label ∈ hidden) (depth rank : Nat) (env : Environment Row)
    (probe : Observation Row) :
    ProbeAt Common.rowLe rank env (observeTy depth (mask hidden (record label field tail))) (.field query probe) ↔
      ProbeAt Common.rowLe rank env (observeTy depth (mask hidden tail)) (.field query probe) := by
  cases rank <;>
    simp [record,mask,observeTy,CommonNominalSyntax.Layer.evalAt,ProbeAt,ProbeStep,MaskedProbeStep,member]

private theorem masked_prefix_optional495 (hidden : List Nat) (label query : Nat) (field tail : Ty)
    (member : label ∈ hidden) (depth rank : Nat) (env : Environment Row)
    (probe : Observation Row) :
    ProbeAt Common.rowLe rank env (observeTy depth (mask hidden (record label field tail))) (.optional query probe) ↔
      ProbeAt Common.rowLe rank env (observeTy depth (mask hidden tail)) (.optional query probe) ∨
        probe = .trivial := by
  cases rank <;>
    simp [record,mask,observeTy,CommonNominalSyntax.Layer.evalAt,ProbeAt,ProbeStep,MaskedProbeStep,member]

private theorem masked_tail_optional_trivial495 (hidden : List Nat) (tail : Ty) (query depth rank : Nat)
    (env : Environment Row)
    (known : ProbeAt Common.rowLe rank env (observeTy depth (mask hidden tail)) .records) :
    ProbeAt Common.rowLe rank env (observeTy depth (mask hidden tail)) (.optional query .trivial) := by
  cases rank <;>
    simpa only [mask, observeTy, CommonNominalSyntax.Layer.evalAt, ProbeAt, ProbeStep,
      CommonNominalFullDemand.maskedProbeStep_mask,
      CommonNominalFullDemand.maskedProbeStep_optional_trivial] using known

/-- An exact whole-carrier characterization for peeling a prefix already
hidden by the outer mask. No arbitrary nonrecord tail is silently coerced
to a record. Optional-trivial observations are secured by the record
profile, and every other field probe is inherited unchanged. -/
theorem mask_hidden_prefix_cancels_iff495 (hidden : List Nat) (label : Nat) (field tail : Ty)
    (member : label ∈ hidden) :
    Equivalent (mask hidden (record label field tail)) (mask hidden tail) ↔
      HasWidthNonFieldProfile495 hidden tail := by
  constructor
  · intro eq depth rank env probe off
    have api := (producerEq_iff_probe _ _).mp ⟨eq.1 depth,eq.2 depth⟩ rank env probe
    exact api.symm.trans (masked_prefix_nonfield495 hidden label field tail depth rank env probe off)
  · intro profile
    have pointwise (depth : Nat) : ProducerEq Common.rowLe
        (observeTy depth (mask hidden (record label field tail))) (observeTy depth (mask hidden tail)) := by
      apply (producerEq_iff_probe _ _).mpr
      intro rank env probe
      have off (no : ¬ isField probe) :=
        (masked_prefix_nonfield495 hidden label field tail depth rank env probe no).trans
          (profile depth rank env probe no).symm
      cases probe with
      | field query sub => exact masked_prefix_required495 hidden label query field tail member depth rank env sub
      | optional query sub =>
        rw [masked_prefix_optional495 hidden label query field tail member depth rank env sub]
        constructor
        · rintro (got|rfl)
          · exact got
          · exact masked_tail_optional_trivial495 hidden tail query depth rank env
              ((profile depth rank env .records (by simp [isField])).mpr (by cases rank <;> trivial))
        · exact Or.inl
      | _ => exact off (by simp [isField])
    exact ⟨fun d => (pointwise d).1,fun d => (pointwise d).2⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
