import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Complete627
import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Fixtures627

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
namespace Fixtures

def labelWire := expectedWire label claimLabel producerOrigin labelDemands
def keepWire := expectedWire keep claimKeep producerOrigin keepDemands

theorem fixed_target_applies_to_both_byte_examples :
    (∃ w, ExactWire label claimLabel producerOrigin labelDemands w ∧
      checkOriginal labelBytes 19 claimLabel w = true) ∧
    (∃ w, ExactWire keep claimKeep producerOrigin keepDemands w ∧
      checkOriginal keepBytes 19 claimKeep w = true) :=
  both_real_sources_apply_to_the_frozen_target scoped_canonical_recursive_release_holds627

def actualReturn : Return :=
  ⟨itemPoint label labelSeat labelList labelWhere,17,1,⟨18,10⟩,[returnEdge label]⟩

theorem exact_source_accepts_only_one_report_and_wire {bytes : ByteArray} {q : Nat}
    {c c' : Report} {w w' : Wire} (good : checkOriginal bytes q c w = true)
    (bad : (c',w') ≠ (c,w)) : checkOriginal bytes q c' w' = false := by
  cases h : checkOriginal bytes q c' w' with
  | false => rfl
  | true =>
    have a : (decodeDocument bytes >>= fun f => realize f q) = some (c,w) := of_decide_eq_true good
    have b : (decodeDocument bytes >>= fun f => realize f q) = some (c',w') := of_decide_eq_true h
    exact False.elim (bad (Option.some.inj (b.symm.trans a)))

/-- All changed fields are checked, not merely the returned diagnosis.
The real-byte replay supplies the individual changed records. -/
theorem a_changed_wire_field_is_refused {A : Type} {bytes : ByteArray} {q : Nat}
    {c : Report} {w w' : Wire}
    (good : checkOriginal bytes q c w = true) (field : Wire → A) (bad : field w' ≠ field w) :
    checkOriginal bytes q c w' = false :=
  exact_source_accepts_only_one_report_and_wire (bytes:=bytes) (q:=q) (c:=c)
    (c':=c) (w:=w) (w':=w') good (fun eq => bad (congrArg field (Prod.mk.inj eq).2))

end Fixtures
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
