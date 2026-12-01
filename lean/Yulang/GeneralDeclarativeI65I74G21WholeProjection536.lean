import Yulang.GeneralDeclarativeI65I74G21IndependentProjection535

namespace Yulang.G21OriginalKind535

open CommonRoleOutermostResolver (All₂)
open GeneralDeclarativeI65 (State Request visible)
open GeneralNominalCenteredHeadMatExpressions (Expr)

/-- All original requested argument positions, not a filter of the readable ones. -/
def projectAllAuthoredInputs536 (s : State) (q : Request) (candidate : Nat)
    (rows : List InputKindCell) : Option (List Expr) :=
  if checkCandidateKindTape s q candidate rows then
    rows.mapM fun c => projectOriginalMixedHead s q (c.wire candidate) c.kinds
  else none

private theorem mapExact {A B : Type} {f : A → Option B} {R : A → B → Prop}
    (localRule : ∀ a b, f a = some b ↔ R a b) {xs : List A} {ys : List B} :
    xs.mapM f = some ys ↔ All₂ R xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons y ys =>
      constructor
      · intro impossible; cases impossible
      · intro bad; cases bad
  | cons a as ih =>
    cases ys with
    | nil =>
      constructor
      · intro h
        rw [List.mapM_cons] at h
        cases he : f a <;> cases ht : as.mapM f <;> simp [he,ht] at h
      · intro bad; cases bad
    | cons b bs =>
      constructor
      · intro assembled
        rw [List.mapM_cons] at assembled
        cases head : f a with
        | none => simp [head] at assembled
        | some one =>
          cases tail : as.mapM f with
          | none => simp [head,tail] at assembled
          | some rest =>
            have eq : one :: rest = b :: bs := by simpa [head,tail] using assembled
            cases eq
            exact .cons ((localRule _ _).mp head) (ih.mp tail)
      · intro h
        cases h with
        | cons head tail =>
          rw [List.mapM_cons]
          simp [(localRule _ _).mpr head,ih.mpr tail]

theorem project_all_inputs_exactly_retains_their_original_authorities536
    {s q candidate rows out} :
    projectAllAuthoredInputs536 s q candidate rows = some out ↔
      checkCandidateKindTape s q candidate rows = true ∧
      All₂ (fun c result => AuthoredFlatProjection s q (c.wire candidate) c.kinds result) rows out := by
  unfold projectAllAuthoredInputs536
  by_cases h : checkCandidateKindTape s q candidate rows = true
  · simp only [h,ite_true,true_and]
    exact mapExact (fun _ _ => the_checked_projection_is_sound_and_complete_on_the_independent_flat_rule)
  · simp [h]

private theorem allPairsLength {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (h : All₂ R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons head rest ih => exact congrArg Nat.succ ih

theorem whole_projected_candidate_keeps_the_actual_requested_arity536
    {s q candidate rows out} (h : projectAllAuthoredInputs536 s q candidate rows = some out) :
    out.length = q.demand.arguments.length := by
  obtain ⟨checks,pairs⟩ := project_all_inputs_exactly_retains_their_original_authorities536.mp h
  obtain ⟨_,_,_,order,_⟩ := candidate_tape_retains_all_actual_argument_ordinals.mp checks
  have len := congrArg List.length order
  exact (allPairsLength pairs).symm.trans (by simpa using len)

private theorem allPairsAt {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (h : All₂ R xs ys) {y : B} (i : Nat) (atY : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ R x y := by
  induction h generalizing i with
  | nil => simp at atY
  | cons h0 h1 ih =>
    cases i with
    | zero => exact ⟨_,rfl,(Option.some.inj atY) ▸ h0⟩
    | succ i =>
      obtain ⟨x,atX,hx⟩ := ih i atY
      exact ⟨x,atX,hx⟩

theorem each_projected_input_is_at_its_own_argument_position536
    {s q candidate rows out} (h : projectAllAuthoredInputs536 s q candidate rows = some out)
    (i : Nat) {result : Expr} (atOut : out[i]? = some result) :
    ∃ c : InputKindCell, rows[i]? = some c ∧ c.ordinal = i ∧
      AuthoredFlatProjection s q (c.wire candidate) c.kinds result := by
  obtain ⟨checks,pairs⟩ := project_all_inputs_exactly_retains_their_original_authorities536.mp h
  obtain ⟨c,atC,grounds⟩ := allPairsAt pairs i atOut
  obtain ⟨_,_,_,order,_⟩ := candidate_tape_retains_all_actual_argument_ordinals.mp checks
  have iBound : i < q.demand.arguments.length := by
    have inList := (List.getElem?_eq_some_iff.mp atC).1
    have len := congrArg List.length order
    simpa using (by simpa using len : rows.length = q.demand.arguments.length) ▸ inList
  have atOrd := congrArg (fun ys : List Nat => ys[i]?) order
  rw [List.getElem?_map,atC,List.getElem?_range iBound] at atOrd
  exact ⟨c,atC,Option.some.inj atOrd,grounds⟩

end Yulang.G21OriginalKind535
