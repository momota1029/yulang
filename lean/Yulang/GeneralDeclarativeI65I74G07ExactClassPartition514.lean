import Yulang.GeneralDeclarativeI65I74G07DirectedAdjacencyIndex514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph)

structure IsFiniteClassRelation514 (r : Graph) : Prop where
  refl : ∀ a, r a a = true
  symm : ∀ a b, r a b = r b a
  trans : ∀ a b c, r a b = true → r b c = true → r a c = true

def bucketRepresentatives514 {Row : Type} (inspect : Nat → Row) (same : Row → Nat → Bool) :
    Nat → List Nat → List (Nat × Nat)
  | 0, _ => []
  | _+1, [] => []
  | gas+1, first::rest =>
    let cls := inspect first
    let members := first :: rest.filter (same cls)
    let later := rest.filter fun n => !same cls n
    (members.map fun x => (x,first)) ++ bucketRepresentatives514 inspect same gas later

private theorem lookup_constant_tag514 (ns : List Nat) (tag q : Nat) :
    (ns.map fun x => (x,tag)).lookup q = if q ∈ ns then some tag else none := by
  induction ns with
  | nil => rfl
  | cons a rest ih =>
    by_cases eq : q = a
    · subst a; simp
    · simp [List.lookup,beq_eq_false_iff_ne.mpr eq,eq,ih]

private theorem first_class_choice_survives_other_class_removal514
    (r : Graph) (laws : IsFiniteClassRelation514 r) (first q : Nat)
    (notHere : r first q = false) (rest : List Nat) :
    (rest.filter fun n => !r first n).find? (fun n => r n q) = rest.find? (fun n => r n q) := by
  rw [List.find?_filter]
  have tests : (fun n => decide ((!r first n) = true ∧ r n q = true)) = (fun n => r n q) := by
    funext n
    cases h : r n q with
    | false => simp
    | true =>
      cases leading : r first n with
      | false => simp
      | true =>
        exact False.elim (Bool.false_ne_true (notHere.symm.trans (laws.trans first n q leading h)))
  rw [tests]

theorem bucketed_first_representative_agrees_with_original_first_member514 {Row : Type}
    (inspect : Nat → Row) (same : Row → Nat → Bool) (r : Graph) (laws : IsFiniteClassRelation514 r)
    (met : ∀ a b, same (inspect a) b = r a b) (gas : Nat) (left : List Nat)
    (enough : left.length ≤ gas) (q : Nat) :
    (bucketRepresentatives514 inspect same gas left).lookup q =
      if q ∈ left then left.find? (fun n => r n q) else none := by
  induction gas generalizing left with
  | zero =>
    have emp : left = [] := List.length_eq_zero_iff.mp (by omega)
    subst left
    rfl
  | succ gas ih =>
    cases left with
    | nil => rfl
    | cons a rest =>
      have test : same (inspect a) = r a := funext (met a)
      have lengthRest : rest.length ≤ gas := by
        simp only [List.length_cons] at enough
        omega
      have lengthLater : (rest.filter fun n => !r a n).length ≤ gas :=
        Nat.le_trans (List.length_filter_le ..) lengthRest
      simp only [bucketRepresentatives514,test,List.lookup_append,lookup_constant_tag514,
        ih _ lengthLater]
      by_cases seen : q ∈ a :: rest
      · rw [ite_eq_left seen]
        cases here : r a q with
        | true =>
          have inHere : q ∈ a :: rest.filter (r a) := by
            rcases List.mem_cons.mp seen with eq|right
            · exact List.mem_cons.mpr (.inl eq)
            · exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨right,here⟩))
          simp [inHere,here]
        | false =>
          have different : q ≠ a := by
            rintro rfl
            exact Bool.false_ne_true (here.symm.trans (laws.refl q))
          have inTail : q ∈ rest := (List.mem_cons.mp seen).resolve_left different
          have notInHere : q ∉ a :: rest.filter (r a) := by
            simp [different,here]
          have inLater : q ∈ rest.filter (fun n => !r a n) := by simp [inTail,here]
          simp only [notInHere, ↓reduceIte,inLater, List.find?_cons,here,
            first_class_choice_survives_other_class_removal514 r laws a q here rest]
          rfl
      · have absentHere : q ∉ a :: rest.filter (r a) := by
          rw [List.mem_cons] at seen ⊢
          simp only [List.mem_filter] at *
          exact fun h => seen (h.elim Or.inl (fun k => Or.inr k.1))
        have absentLater : q ∉ rest.filter (fun n => !r a n) :=
          fun p => seen (List.mem_cons_of_mem _ (List.mem_filter.mp p).1)
        simp [seen,absentHere,absentLater]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
