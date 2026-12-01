import Yulang.GeneralDeclarativeI65I74G21ProjectionDiscovery536
import Yulang.GeneralDeclarativeI65I74G21WholeProjection536

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Request visible Model Fits)
open GeneralDeclarations (Declaration)
open GeneralNominalCenteredHeadMatExpressions (Expr)

def discoverInput536 (s : State) (q : Request) (candidate arg : Nat) :
    Option DiscoveredProjection536 :=
  (discoverAuthoredProjections536 s q candidate arg).head?

/-- Completeness is for the actual flat language of C535. Failure leaves
the authored input unread; it does not produce a typed negative. -/
def discoverEveryInput536 (s : State) (q : Request) (candidate : Nat) :
    Option (List DiscoveredProjection536) := do
  let d ← (visible s q)[candidate]?
  if d.head.length = q.demand.arguments.length then
    (List.range q.demand.arguments.length).mapM (discoverInput536 s q candidate)
  else none

def EveryArgumentHasFlatSource536 (s : State) (q : Request) (candidate : Nat) : Prop :=
  (∃ d : Declaration, (visible s q)[candidate]? = some d ∧ d.head.length = q.demand.arguments.length) ∧
  ∀ a : Fin q.demand.arguments.length,
    ∃ source : DiscoveredProjection536,
      source.wire.candidateOrdinal = candidate ∧ source.wire.argumentOrdinal = a.val ∧
      AuthoredFlatProjection s q source.wire source.kinds source.code

private theorem existence_mapM536 {A B : Type} {f : A → Option B} (xs : List A) :
    (∃ ys, xs.mapM f = some ys) ↔ ∀ a ∈ xs, ∃ b, f a = some b := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.mapM_cons]
    cases h : f a with
    | none => simp [h]
    | some b =>
      cases r : rest.mapM f with
      | none =>
        have bad : ¬ ∃ ys, rest.mapM f = some ys := by simp [r]
        have missing := mt ih.mpr bad
        simp [h,missing]
      | some bs =>
        have valid := ih.mp ⟨bs,r⟩
        simp [h]
        exact valid

private theorem membership_implies_head_exists536 {A : Type} {xs : List A} {x : A}
    (h : x ∈ xs) : ∃ y, xs.head? = some y := by
  cases xs with
  | nil => cases h
  | cons first rest => exact ⟨first,rfl⟩

private theorem existing_head_is_member536 {A : Type} {xs : List A} {x : A}
    (h : xs.head? = some x) : x ∈ xs := by
  cases xs with
  | nil => cases h
  | cons first rest =>
    cases Option.some.inj h
    exact List.mem_cons_self ..

theorem every_argument_discovery_exists_iff_the_original_scoped_source_is_complete536
    {s q candidate} :
    (∃ rows, discoverEveryInput536 s q candidate = some rows) ↔
      EveryArgumentHasFlatSource536 s q candidate := by
  constructor
  · rintro ⟨rows,succeeded⟩
    unfold discoverEveryInput536 at succeeded
    obtain ⟨d,vis,check⟩ := Option.bind_eq_some_iff.mp succeeded
    split at check
    · rename_i sameLen
      have all := (existence_mapM536 _).mp ⟨rows,check⟩
      refine ⟨⟨d,vis,sameLen⟩,?_⟩
      intro a
      obtain ⟨r,seen⟩ := all a.val (List.mem_range.mpr a.isLt)
      exact ⟨r,discovery_is_exact_for_all_authored_origin_pairs536.mp (existing_head_is_member536 seen)⟩
    · cases check
  · rintro ⟨⟨d,vis,len⟩,covered⟩
    unfold discoverEveryInput536
    rw [vis]
    change ∃ rows, (if d.head.length = q.demand.arguments.length then
      (List.range q.demand.arguments.length).mapM (discoverInput536 s q candidate) else none) = some rows
    simp only [len,ite_true]
    apply (existence_mapM536 _).mpr
    intro a present
    obtain ⟨r,wrote⟩ := covered ⟨a,List.mem_range.mp present⟩
    exact membership_implies_head_exists536 (discovery_is_exact_for_all_authored_origin_pairs536.mpr wrote)

theorem selecting_the_first_receipt_does_not_change_any_fitted_authored_code536
    {s q i a} {x y : DiscoveredProjection536} (picked : discoverInput536 s q i a = some x)
    (candidate : y.wire.candidateOrdinal = i) (argument : y.wire.argumentOrdinal = a)
    (valid : AuthoredFlatProjection s q y.wire y.kinds y.code)
    (m : Model) (fit : Fits s m) :
    x.kinds = y.kinds ∧ x.code = y.code := by
  have member := existing_head_is_member536 picked
  obtain ⟨c,b,one⟩ := discovery_is_exact_for_all_authored_origin_pairs536.mp member
  apply same_original_projected_head_is_stable_under_alternate_fitted_origin_receipts
    (c.trans candidate.symm) (b.trans argument.symm)
    (the_checked_projection_is_sound_and_complete_on_the_independent_flat_rule.mpr one)
    (the_checked_projection_is_sound_and_complete_on_the_independent_flat_rule.mpr valid) m fit

end Yulang.G21OriginalKind535
