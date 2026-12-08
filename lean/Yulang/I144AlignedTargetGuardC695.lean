import Yulang.I144StructuralTargetC695

namespace Yulang.I144.C695.StructuralTarget
open C693.GenericFamily (Decl semantics)
open C694.ProductCover (evalAt)
open C690.HandlerComposition (operation)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Binding Typing)

inductive Targets (t : Tree α true) where
  | any
  | aligned (goal : t.Target)
  | both (a b : Targets t)

def Targets.denote {t : Tree α true} : Targets t → Common.Ty
  | .any => .top
  | .aligned u => t.denote u
  | .both a b => .inter a.denote b.denote

theorem Targets.exact_envelope {t : Tree α true} (target : Targets t) :
    Common.Subtype t.envelope target.denote ↔ ∀ x, Common.Subtype (t.read x) target.denote := by
  induction target with
  | any =>
    exact ⟨fun _ _ => CommonEffectTypeNormalisation.subtype_top _,
      fun _ => CommonEffectTypeNormalisation.subtype_top _⟩
  | aligned u => exact t.exact_envelope u
  | both a b ha hb =>
    refine (Common.common_inter_is_meet _ _ _).trans ?_
    refine (and_congr ha hb).trans ?_
    exact ⟨fun h x => (Common.common_inter_is_meet _ _ _).mpr ⟨h.1 x,h.2 x⟩,
      fun h => ⟨fun x => ((Common.common_inter_is_meet _ _ _).mp (h x)).1,
        fun x => ((Common.common_inter_is_meet _ _ _).mp (h x)).2⟩⟩

theorem Targets.exact_samples {t : Tree α true} (target : Targets t) :
    (∀ x ∈ t.samples, Common.Subtype (t.read x) target.denote) ↔
      ∀ x, Common.Subtype (t.read x) target.denote := by
  induction target with
  | any => exact ⟨fun _ _ => CommonEffectTypeNormalisation.subtype_top _,fun h x _ => h x⟩
  | aligned u => exact t.exact_samples u
  | both a b ha hb =>
    refine ⟨fun cases x => ?_,fun h x _ => h x⟩
    apply (Common.common_inter_is_meet _ _ _).mpr
    exact ⟨ha.mp (fun y mem => ((Common.common_inter_is_meet _ _ _).mp (cases y mem)).1) x,
      hb.mp (fun y mem => ((Common.common_inter_is_meet _ _ _).mp (cases y mem)).2) x⟩

/-- A target-directed certificate consumes the *same* local-assignment
space as the exact shadow. It does not select an assignment for the arm. -/
theorem shadow_guard {arm : Yulang.I141.C675.Resolved s} (d : Decl n) (readout : Shadow.Readout d arm)
    (tree : Tree (Fin d.locals → Common.Ty) true) (target : Targets tree) (row : Common.Row)
    (exact_readout : ∀ l, tree.read l = evalAt readout.type l) :
    Shadow.obligation d readout (target.denote,row) ↔ Common.Subtype tree.envelope target.denote := by
  refine Iff.trans ?_ target.exact_envelope.symm
  change (∀ l, Common.Subtype (evalAt readout.type l) target.denote) ↔ _
  exact ⟨fun h l => (exact_readout l).symm ▸ h l,fun h l => exact_readout l ▸ h l⟩

theorem all_arms_aligned {arm : Yulang.I141.C675.Resolved s} (d : Decl n) (readout : Shadow.Readout d arm)
    (tree : Tree (Fin d.locals → Common.Ty) true) (target : Targets tree) (row : Common.Row)
    (exact_readout : ∀ l, tree.read l = evalAt readout.type l)
    (table : List (Decl n)) (v : Fin n → Common.Ty) (env : List (Binding s)) (input : Computation) :
    (∀ l, Typing (semantics table v) (operation env (d.interpret v) l input)
      arm.embed (target.denote,row)) ↔ Common.Subtype tree.envelope target.denote :=
  (Shadow.obligation_exact d readout table v env input (target.denote,row)).symm.trans
    (shadow_guard d readout tree target row exact_readout)

end Yulang.I144.C695.StructuralTarget
