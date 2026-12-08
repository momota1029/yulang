import Yulang.I144ReifyAlignedTargetC695

namespace Yulang.I144.C695.StructuralTarget.Controls
open CommonEffectRequestGeneration (Computation)
open C694 (Closed eval)
open C694.ProductCover (evalAt)
open C694.Envelope (hull)
open NestedFinite

def nestedCode (a b : Closed) : Closed :=
  arrowExpr (arrowExpr (.pair (.variant 0 a) (arrowExpr b)))

def source := declaration.input
def wide : Closed := nestedCode .top .bottom
def narrow : Closed := nestedCode .bottom .bottom
def unionOfEnds : Closed := .union (nestedCode .top .top) (nestedCode .bottom .bottom)

theorem double_inversion (a b : Common.Ty) :
    Common.Subtype (t a) (t b) ↔ Common.Subtype a b ∧ Common.Subtype b a := by
  have hl (x y : Common.Ty) : Common.Subtype (arrow x) (arrow y) ↔ Common.Subtype y x :=
    ⟨fun h => ((Common.common_arrow_iff _ _ _ _ _ _ _ _).mp h).1,
     fun h => (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
       ⟨h,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩⟩
  unfold t inner
  rw [hl,hl]
  exact (Common.common_pair_iff _ _ _ _).trans (and_congr (Common.common_variant_iff _ _ _) (hl _ _))

theorem no_single_aligned_world (x : Common.Ty) :
    Common.Subtype (t x) (t x) ∧ ∃ v, ¬ Common.Subtype (t v) (t x) := by
  refine ⟨Common.subtype_refl _,?_⟩
  by_cases ht : Common.Subtype (t .top) (t x)
  · refine ⟨.bottom,fun hb => ?_⟩
    exact C694.RepresentativeObstruction.top_not_bottom
      (Common.subtype_trans ((double_inversion .top x).mp ht).1
        ((double_inversion .bottom x).mp hb).2)
  · exact ⟨.top,ht⟩

theorem hull_wide : hull true source = wide := rfl

theorem all_wide (l : Fin 1 → Common.Ty) : Common.Subtype (evalAt source l) (eval wide) :=
  hull_wide ▸ C694.Envelope.direction_hull source
    (CommonEffectRequestGeneration.localEnv Empty.elim l) (C694.Envelope.local_rows l) true

theorem narrow_fails_at_top : ¬ Common.Subtype (evalAt source topLocal) (eval narrow) := by
  change ¬ Common.Subtype (t .top) (t .bottom)
  exact fun h => C694.RepresentativeObstruction.top_not_bottom ((double_inversion _ _).mp h).1

theorem endpoint_union_tests_but_fails :
    Common.Subtype (evalAt source topLocal) (eval unionOfEnds) ∧
    Common.Subtype (evalAt source bottomLocal) (eval unionOfEnds) ∧
    ∃ l, ¬ Common.Subtype (evalAt source l) (eval unionOfEnds) := by
  have plus : Common.Subtype (t .top) (eval unionOfEnds) :=
    fun _ => CommonFinite.producerLe_union_left _ _
  have minus : Common.Subtype (t .bottom) (eval unionOfEnds) :=
    fun _ => CommonFinite.producerLe_union_right _ _
  refine ⟨plus,minus,?_⟩
  obtain ⟨_,j,fail⟩ := no_finite_common_target_cover [.top,.bottom]
  refine ⟨fun _ => tag j,fun pass => fail (Common.subtype_trans pass ?_)⟩
  change Common.Subtype (.union (t .top) (t .bottom)) (target [.top,.bottom])
  exact (Common.common_union_is_join _ _ _).mpr
    ⟨target_includes_sample [.top,.bottom] .top (List.mem_cons_self),
      target_includes_sample [.top,.bottom] .bottom (List.mem_cons_of_mem _ List.mem_cons_self)⟩

def authoredReadout : Shadow.Readout decl arm :=
  ⟨source,fun _ _ Γ act l out => arm_models _ Γ act out l⟩

theorem actual_shadow_uses_authored_shape :
    (Shadow.read decl arm).isSome = true := by decide +kernel

theorem actual_wide_guard (row : Common.Row) :
    Shadow.obligation decl authoredReadout (eval wide,row) :=
  all_wide

end Yulang.I144.C695.StructuralTarget.Controls
