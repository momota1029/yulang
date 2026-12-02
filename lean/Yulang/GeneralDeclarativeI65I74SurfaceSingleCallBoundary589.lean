import Yulang.GeneralDeclarativeI65I74SurfaceWrittenFileReference589

/-! No cross-occurrence reuse within a single C570 File. This is a
consequence of the original one-call scope, not a claim about multi-call Yulang. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open Runner588

private theorem filter_length_one_determines_index {α : Type} {p : α → Bool}
    {l : List α} {i j : Nat} {a b : α} (bound : (l.filter p).length ≤ 1)
    (getA : l[i]? = some a) (getB : l[j]? = some b) (pa : p a = true) (pb : p b = true) :
    i = j := by
  induction l generalizing i j with
  | nil => simp at getA
  | cons x xs ih =>
    have smaller : (xs.filter p).length ≤ 1 := by
      by_cases hx : p x = true
      · rw [List.filter_cons_of_pos hx] at bound
        simp only [List.length_cons] at bound
        omega
      · rwa [List.filter_cons_of_neg hx] at bound
    cases i with
    | zero =>
      have xa : x = a := Option.some.inj getA
      subst x
      cases j with
      | zero => rfl
      | succ j =>
        have bm : b ∈ xs := List.mem_of_getElem? getB
        have bm' := List.mem_filter.mpr ⟨bm,pb⟩
        have no : xs.filter p = [] := by
          rw [List.filter_cons_of_pos pa] at bound
          exact List.length_eq_zero_iff.mp (by simp only [List.length_cons] at bound; omega)
        simp [no] at bm'
    | succ i =>
      cases j with
      | zero =>
        have xb : x = b := Option.some.inj getB
        subst x
        have am : a ∈ xs := List.mem_of_getElem? getA
        have am' := List.mem_filter.mpr ⟨am,pa⟩
        have no : xs.filter p = [] := by
          rw [List.filter_cons_of_pos pb] at bound
          exact List.length_eq_zero_iff.mp (by simp only [List.length_cons] at bound; omega)
        simp [no] at am'
      | succ j => exact congrArg Nat.succ (ih smaller getA getB)

theorem original_scope_has_only_one_actual_invocation
    {f : File} {i j : Nat} {a b : Call} (sc : SyntaxScope f)
    (ca : CallAt f i a) (cb : CallAt f j b) : i = j := by
  let p : Located Statement → Bool := fun v => match v.value with
    | .invocation _ => true | _ => false
  unfold SyntaxScope at sc
  simp only [Bool.and_eq_true_iff] at sc
  have upper : (f.statements.filter p).length ≤ 1 := of_decide_eq_true sc.2
  obtain ⟨ar,ga,ta⟩ := Raw576.original_get_row ca
  obtain ⟨br,gb,tb⟩ := Raw576.original_get_row cb
  exact filter_length_one_determines_index upper ga gb (by simp [p,ta]) (by simp [p,tb])

theorem one_file_cannot_admit_positive_pairs_at_distinct_occurrences
    {f : File} {i j : Nat} {r r' : SelectedReport} {w w' : SurfaceWire}
    (a : checkOriginalFile588 f i (.source r) (.source w) = true)
    (b : checkOriginalFile588 f j (.source r') (.source w') = true) :
    i = j ∧ r = r' ∧ w = w' := by
  have h := (original_file_acceptance_iff_authored_reference _ _ _ _).mp a
  have h' := (original_file_acceptance_iff_authored_reference _ _ _ _).mp b
  have hView := h
  have hView' := h'
  obtain ⟨sc,c,_,_,ca,_⟩ := hView
  obtain ⟨_,c',_,_,cb,_⟩ := hView'
  have eq := original_scope_has_only_one_actual_invocation sc ca cb
  subst j
  exact ⟨rfl,any_two_authored_references_have_the_same_finite_pair h h'⟩

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
