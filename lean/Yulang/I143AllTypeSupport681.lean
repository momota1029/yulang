import Yulang.I143ReferenceSupport681
import Yulang.I143CandidateCheck681

/-! Every concrete Common type has finite variant support, including
nested external states and legacy blocks. The proof is about stored
finite syntax; the separate depth induction handles all unfolding. -/
namespace Yulang.I143.C681.AllTypeSupport

open Common (Row Ty Subtype arrow)
open CommonSyntax (Layer State ofOldLayer)
open StableTagSupport (supported)
open ReferenceSupport (refs finiteState finiteRef captured blockLayer capturedBody
  node_finite block_finite captured_finite)
open AdaptiveTags (next)

private def oldGraph : CommonSyntax.Graph Row (RegularInferenceModel.State Row) :=
  fun s => ofOldLayer (RegularInferenceModel.graph Row s)

private theorem old_map (l : RegularValueTypes.Layer Row ι) (f : ι → κ) :
    ofOldLayer (l.map f) = (ofOldLayer l).map f := by
  induction l <;> simp [RegularValueTypes.Layer.map,CommonSyntax.Layer.map,ofOldLayer, *]

private theorem old_blocks (body : List (RegularValueTypes.Layer Row (Nat ⊕ RegularInferenceModel.State Row)))
    (i : Nat) :
    oldGraph (.block body i) = ((body.map ofOldLayer)[i]?.getD .bottom).map
      (Sum.elim (RegularInferenceModel.State.block body) id) := by
  unfold oldGraph RegularInferenceModel.graph
  rw [old_map,List.getElem?_map]
  cases same : body[i]? <;> rfl

private theorem old_finite (s : RegularInferenceModel.State Row) : finiteState oldGraph s := by
  apply RegularInferenceModel.State.rec
    (motive_1 := finiteState oldGraph)
    (motive_2 := fun l => captured oldGraph (ofOldLayer l))
    (motive_3 := fun b => capturedBody oldGraph (b.map ofOldLayer))
    (motive_4 := fun l => blockLayer oldGraph (ofOldLayer l))
    (motive_5 := finiteRef oldGraph)
  case node =>
    intros a nodes
    exact node_finite oldGraph _ nodes
  case block =>
    intros body start external
    exact block_finite oldGraph (body.map ofOldLayer) (.block body) (old_blocks body) external start
  all_goals
    intros
    simp_all [captured,blockLayer,capturedBody,finiteRef,refs,ofOldLayer,
      List.mem_append,List.mem_cons,or_imp] <;> assumption

private theorem legacy_finite (s : RegularInferenceModel.State Row) :
    finiteState (CommonSyntax.graph Row) (.legacy s) := by
  obtain ⟨S,valid⟩ := old_finite s
  refine ⟨S,fun d => ?_⟩
  rw [CommonSyntax.observe_morphism oldGraph (CommonSyntax.graph Row) State.legacy (fun _ => rfl)]
  exact valid d

theorem state_finite (s : State Row) : finiteState (CommonSyntax.graph Row) s := by
  let G := CommonSyntax.graph Row
  apply CommonSyntax.State.rec
    (motive_1 := finiteState G)
    (motive_2 := captured G)
    (motive_3 := capturedBody G)
    (motive_4 := blockLayer G)
    (motive_5 := finiteRef G)
  case node =>
    intros l h
    exact node_finite G _ h
  case block =>
    intros body start external
    exact block_finite G body (.block body) (fun _ => rfl) external start
  case legacy =>
    intro a
    exact legacy_finite a
  all_goals
    intros
    simp_all [captured,blockLayer,capturedBody,finiteRef,refs,
      List.mem_append,List.mem_cons,or_imp] <;> assumption

theorem any_support (U : Ty) : ∃ S : List Nat, supported U S := by
  obtain ⟨S,valid⟩ := state_finite (.node U)
  exact ⟨S,fun d => valid (d+1)⟩

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I143.C679.NoFiniteProbes (tagged)
open C680.FreeAxisFamily (input unitTy row)
open ArgumentProjection (knownDomain)

/-- The label is selected from the supplied concrete upper, not the
inferred term or a purported solver answer. All effect information
in the fixed comparison is the original captured continuation's. -/
theorem arbitrary_upper_one_test (U : Ty) :
    ∃ S : List Nat, supported U S ∧
      ∀ (key : Nat) (immediate : Row),
        Declarative (input key 0 1) (U,immediate) ↔
          Subtype (arrow (knownDomain (tagged (next S))) Common.rowEmpty unitTy (row key)) U := by
  obtain ⟨S,held⟩ := any_support U
  exact ⟨S,held,fun key im => CandidateCheck.one_check key (U,im) S held⟩

end Yulang.I143.C681.AllTypeSupport
