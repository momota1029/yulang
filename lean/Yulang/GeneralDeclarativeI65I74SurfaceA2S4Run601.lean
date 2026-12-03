import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Normalize601
import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Compose601

/-! Execute the actual finite nested solver on each written one-field block.
The source-facing compact representation is compared with its computed
template, not assumed to represent a nominal model. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
open SurfaceA2Goal594
open SurfaceA1Goal570 (RecBinder returned rhsType itemType labelKey)
open CommonNominalFullCarrier (Ty Equivalent Subtype subtype_refl subtype_trans)
open GeneralNominalCommonBridge (Assignment)
open RegularSchemeInference (infer)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)

def activeAt (s : Scheme) (i : Nat) : Bool :=
  match s.item with | .named .. => false | .recursive j _ => i == j

def runFieldReturn (s : Scheme) (i : Nat) (r : RecBinder) (p : Ty) : Option Ty :=
  let bs := s.originalPrefix.edges
  let l := labelKey r.field
  if (rhsType i,returned i) ∈ bs then
    if activeAt s i then
      let k := itemType s.originalPrefix.callOwner
      if (returned i,k) ∈ bs ∧ (k,returned i) ∈ bs then
        (infer Kernel.rowCheck (Kernel.fieldGraph 0 1 l) Kernel.threeEdges 2).bind
          fun s => Kernel.packSolvedAt s (fun j => if j = 0 then p else .bottom) 2
      else none
    else
      (infer Kernel.rowCheck (Kernel.fieldGraph 0 1 l) Kernel.twoEdges 0).bind
        fun s => Kernel.packSolvedAt s (fun _ => p) 0
  else none

theorem closePositive_monotone (l : Nat) {p q : Ty} (below : Subtype p q) :
    Subtype (closePositive l p) (closePositive l q) :=
  closePositive_is_least_postfixed_extension l
    (subtype_trans below (closePositive_contains_original_parameter l q))
    (closePositive_satisfies_the_one_way_record_bound l q)

private theorem bottom_subtype (x : Ty) : Subtype .bottom x := by
  intro d
  apply (CommonNominalFullDemand.producerLe_iff_probe _ _).mpr
  intro rank env obs _
  exact CommonNominalFullDemand.probeAt_bottom rank obs

private theorem union_bottom_equiv (x : Ty) : Equivalent (.union x .bottom) x := by
  refine ⟨(CommonNominalFullCarrier.common_union_is_join x .bottom x).mpr
    ⟨subtype_refl _,bottom_subtype _⟩,?_⟩
  intro d
  exact CommonNominalFullDemand.producerLe_union_left _ _

private theorem close_join_bottom (l : Nat) (p : Ty) :
    Equivalent (closePositive l (.union p .bottom)) (closePositive l p) :=
  ⟨closePositive_monotone l (union_bottom_equiv p).1,
   closePositive_monotone l (union_bottom_equiv p).2⟩

private theorem run_without_alias {s : Scheme} {i : Nat} {r : RecBinder}
    (edge : (rhsType i,returned i) ∈ s.originalPrefix.edges)
    (inactive : activeAt s i = false) (p : Ty) :
    ∃ t, runFieldReturn s i r p = some t ∧ Equivalent t (closePositive (labelKey r.field) p) := by
  let l := labelKey r.field
  have solved := (Kernel.actual_solver_emits_literal_packed_templates l
    (fun _ => p) (fun _ => .bottom)).1
  refine ⟨Kernel.pack (Kernel.twoBody l p) 0,?_,
    Kernel.computed_unaliased_pack_equivalent_to_specialized_positive_recipe l p⟩
  unfold runFieldReturn
  simpa [edge,inactive] using solved

private theorem run_with_source_alias {s : Scheme} {i : Nat} {r : RecBinder}
    (edge : (rhsType i,returned i) ∈ s.originalPrefix.edges)
    (alias : activeAt s i = true)
    (both : (returned i,itemType s.originalPrefix.callOwner) ∈ s.originalPrefix.edges ∧
      (itemType s.originalPrefix.callOwner,returned i) ∈ s.originalPrefix.edges) (p : Ty) :
    ∃ t, runFieldReturn s i r p = some t ∧ Equivalent t (closePositive (labelKey r.field) p) := by
  let l := labelKey r.field
  have solved := (Kernel.actual_solver_emits_literal_packed_templates l (fun _ => .bottom)
    (fun j => if j = 0 then p else .bottom)).2
  refine ⟨Kernel.pack (Kernel.threeBody l p .bottom) 2,?_,
    eqv_trans (Kernel.computed_aliased_pack_equivalent_to_one_joint_parameter l p .bottom)
      (close_join_bottom l p)⟩
  unfold runFieldReturn
  simpa [edge,alias,both] using solved

theorem every_written_recursive_row_runs_the_actual_solver_recipe
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix)
    (choice : ExactItemRead f q c s.item) {i : Nat} {r : RecBinder}
    (orig : OriginRec f i r) (p : Ty) :
    ∃ t, runFieldReturn s i r p = some t ∧
      Equivalent t (closePositive (labelKey r.field) p) := by
  have base := (pre.2.2.2.2.1 (rhsType i,returned i)).mpr (Or.inl ⟨i,r,orig,rfl⟩)
  cases ci : s.item with
  | named j n t => exact run_without_alias base (by simp [activeAt,ci]) p
  | recursive j rr =>
    by_cases atChosen : i = j
    · subst j
      rw [ci] at choice
      obtain ⟨written,earlier,a,op⟩ := choice
      have one := rec_at_position_has_a_unique_binder orig written
      subst rr
      have eq₁ := (pre.2.2.2.2.1 (returned i,itemType q)).mpr
        (Or.inr ⟨i,r,r.name,a,earlier,orig,op,rfl,Or.inl rfl⟩)
      have eq₂ := (pre.2.2.2.2.1 (itemType q,returned i)).mpr
        (Or.inr ⟨i,r,r.name,a,earlier,orig,op,rfl,Or.inr rfl⟩)
      exact run_with_source_alias base (by simp [activeAt,ci]) (by rw [pre.1]; exact ⟨eq₁,eq₂⟩) p
    · exact run_without_alias base (by simp [activeAt,ci,atChosen]) p

theorem original_bytes_only_runner_has_an_actual_solver_witness_for_every_recursion
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (auth : S1.File596.AuthoredFile b f) (call : CallAt f q c) :
    ∃ s, lowerOriginal b q = some s ∧ ExactScheme f q c s ∧
      ∀ i r, OriginRec f i r → ∀ params : Assignment, ∃ computed,
        runFieldReturn s i r (params (returned i)).1 = some computed ∧
        Equivalent computed (instantiate s params (returned i)).1 := by
  obtain ⟨s,got,data⟩ := unchanged_scoped_S4_correlated_scheme_holds b f q c auth call
  refine ⟨s,got,data,?_⟩
  intro i r orig params
  obtain ⟨out,hit,see⟩ := every_written_recursive_row_runs_the_actual_solver_recipe
    data.prefixExact data.itemExact orig (params (returned i)).1
  exact ⟨out,hit,(instantiate_return_finds_own_original_recipe params data.recsExact orig).symm ▸ see⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
