import Yulang.I146RecordWidthGenericClosureC702

/-! Discharging a record width depends only on the generated type's
outer constructor. In an ordinary saved poly use, moving allocated
formal slots does not change which checks are discharged or any
source-owned name. This is infrastructure for multiple uses, not
a polymorphic-escape or principal-type theorem. -/
namespace Yulang.I146.C702.Records

open Yulang.I145.C697.Emitter

theorem discharge_test_is_invariant_under_all_name_renamings (q : Need n) (f : Name n → Name n) :
    earlyWidth (q.rename f) = earlyWidth q := by
  cases q with
  | eff l r => rfl
  | val l r => cases l <;> cases r <;> rfl

theorem record_width_discharge_commutes_with_slot_renaming (b : Step n) (f : Name n → Name n) :
    trimWidth (b.rename f) = (trimWidth b).rename f := by
  rcases b with ⟨c,q,frame⟩
  unfold trimWidth Step.rename
  simp only [List.filter_map,Function.comp_def,discharge_test_is_invariant_under_all_name_renamings]

theorem record_width_discharge_does_not_inspect_purification (b : Step n) :
    trimWidth b.purify = (trimWidth b).purify := rfl

theorem moving_a_saved_poly_value_commutes_with_record_width_discharge
    (b : Step n) (first last next : Nat) :
    use (.poly (trimWidth b) first last) next =
      (trimWidth (use (.poly b first last) next).1,(use (.poly b first last) next).2) := by
  simp only [use,record_width_discharge_does_not_inspect_purification,record_width_discharge_commutes_with_slot_renaming]

theorem earlier_formal_is_not_renamed (first last next j : Nat) (prior : j < first) :
    move (n := n) first last next (localName j) = localName j := by
  simp [move,localName,show ¬first ≤ j by omega]

theorem each_real_use_moves_exactly_its_local_interval (b : Step n) (first last next : Nat) :
    (use (.poly b first last) next).2 = next + (last-first) := rfl

theorem two_successive_poly_uses_make_distinct_formal_names
    (first last next i j : Nat) (insideI : first ≤ i ∧ i < last) (insideJ : first ≤ j ∧ j < last) :
    move (n := n) first last next (localName i) ≠
      move (n := n) first last (next+(last-first)) (localName j) := by
  have different : next+(i-first) ≠ next+(last-first)+(j-first) := by omega
  simpa [move,localName,insideI.1,insideI.2,insideJ.1,insideJ.2] using different

end Yulang.I146.C702.Records
