import Yulang.GeneralDeclarativeI65I74G07VerifiedDagRankC415Packet515

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

def writeDagWordStep515 (incoming : Nat → List Nat) (own : Nat → Nat)
    (table : RankContributionIndex515) (a : Nat) : RankContributionIndex515 :=
  table.insert a (own a ||| wordUnionOfRows515 (fun b => table.getD b 0) (incoming a))

theorem no_write_to_a_key_preserves_its_old_word_through_the_entire_fold515
    (incoming : Nat → List Nat) (own : Nat → Nat)
    (pending : List Nat) (tab : RankContributionIndex515) (a : Nat) (absent : a ∉ pending) :
    (pending.foldl (writeDagWordStep515 incoming own) tab).getD a 0 = tab.getD a 0 := by
  induction pending generalizing tab with
  | nil => rfl
  | cons b bs ih =>
    have different : b ≠ a := fun eq => absent (List.mem_cons.mpr (.inl eq.symm))
    have tail : a ∉ bs := fun hit => absent (List.mem_cons_of_mem _ hit)
    simp only [List.foldl_cons,ih _ tail,writeDagWordStep515,Std.TreeMap.getD_insert]
    have ne : compare b a ≠ .eq := by simpa using different
    simp [ne]

theorem word_union_depends_only_on_the_listed_predecessors515
    (l : List Nat) (r q : Nat → Nat) (same : ∀ a ∈ l, r a = q a) :
    wordUnionOfRows515 r l = wordUnionOfRows515 q l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    unfold wordUnionOfRows515
    rw [same a List.mem_cons_self, ih (fun n hit => same n (List.mem_cons_of_mem _ hit))]

def WritesOnlyAfterActualPredecessors515 (incoming : Nat → List Nat) : List Nat → List Nat → Prop
  | _, [] => True
  | seen, a :: tail =>
    a ∉ seen ∧ a ∉ tail ∧
      (∀ u ∈ incoming a, u ∈ seen ∧ u ∉ tail) ∧
      WritesOnlyAfterActualPredecessors515 incoming (a::seen) tail

theorem forward_fold_with_actual_predecessors_already_written_solves_every_local_equation515
    (incoming : Nat → List Nat) (own : Nat → Nat) (seen order : List Nat)
    (space : RankContributionIndex515)
    (valid : WritesOnlyAfterActualPredecessors515 incoming seen order) (a : Nat) (hit : a ∈ order) :
    localDagWordEquation515 incoming own
      (fun b => (order.foldl (writeDagWordStep515 incoming own) space).getD b 0) a := by
  induction order generalizing seen space with
  | nil => simp at hit
  | cons q rest ih =>
    obtain ⟨qFresh,qUnique,neighbors,ordered⟩ := valid
    rcases List.mem_cons.mp hit with eq|tail
    · subst a
      let updated := writeDagWordStep515 incoming own space q
      have lookupQ :
          (rest.foldl (writeDagWordStep515 incoming own) updated).getD q 0 =
            own q ||| wordUnionOfRows515 (fun b => space.getD b 0) (incoming q) := by
        rw [no_write_to_a_key_preserves_its_old_word_through_the_entire_fold515 _ _ _ _ q qUnique]
        simp [updated,writeDagWordStep515]
      have preserve (b : Nat) (inRow : b ∈ incoming q) :
          space.getD b 0 = (rest.foldl (writeDagWordStep515 incoming own) updated).getD b 0 := by
        obtain ⟨seenB,never⟩ := neighbors b inRow
        have diff : q ≠ b := fun eq => qFresh (eq.symm ▸ seenB)
        have ne : compare q b ≠ .eq := by simpa using diff
        rw [no_write_to_a_key_preserves_its_old_word_through_the_entire_fold515 _ _ _ _ b never]
        simp [updated,writeDagWordStep515,Std.TreeMap.getD_insert,ne]
      unfold localDagWordEquation515
      simp only [List.foldl_cons]
      change (rest.foldl (writeDagWordStep515 incoming own) updated).getD q 0 =
        own q ||| wordUnionOfRows515
          (fun b => (rest.foldl (writeDagWordStep515 incoming own) updated).getD b 0) (incoming q)
      rw [lookupQ,word_union_depends_only_on_the_listed_predecessors515 _ _ _ preserve]
    · exact ih _ _ ordered tail

theorem forward_build_passes_equation_validation_if_the_supplied_order_meets_the_contract515
    (scope order : List Nat) (incoming : Nat → List Nat) (own : Nat → Nat)
    (covers : scope ⊆ order) (ordered : WritesOnlyAfterActualPredecessors515 incoming [] order) :
    let table := buildDAGWords515 incoming own order
    verifyLocalDAGWords515 scope incoming own (fun a => table.getD a 0) = true := by
  apply List.all_eq_true.mpr
  intro a active
  apply beq_iff_eq.mpr
  exact forward_fold_with_actual_predecessors_already_written_solves_every_local_equation515
    incoming own [] order {} ordered a (covers active)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
