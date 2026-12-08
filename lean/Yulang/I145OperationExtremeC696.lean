import Yulang.I145SignedBoundsC696
import Yulang.I144ArmCommonTargetC694

namespace Yulang.I145.C696.Operation
open Yulang.I144
open CommonEffectRecursiveSource (Typing Binding Expr SemanticSignature)
open CommonEffectRequestGeneration (Declaration Computation Permission)
open C690.HandlerComposition (operation returns)
open C690.CaptureTransport (Env typing_refines)
open C694.FiniteCover (handler_common_target frame)
open Core.PresenceGeneration (Comp)
open Common (Ty)
open C693.GroundSchema (declaration)

def liveSigns (d : Declaration Empty) (j : Fin d.locals) : Signs :=
  (writtenSigns j d.input).join (writtenSigns j d.output).flip

def oneAssignment (d : Declaration Empty) : Fin d.locals → Ty :=
  actualExtreme (liveSigns d)

abbrev sig (d : Declaration Empty) := (declaration d).interpret Fin.elim0

theorem operation_env_refines (d : Declaration Empty)
    (oneSided : ∀ j, (liveSigns d j).oneSided = true)
    (S : List SemanticSignature) (Γ : List (Binding s)) (act : Computation)
    (actual : Fin d.locals → Ty) :
    Env S (operation Γ (sig d) (oneAssignment d) act) (operation Γ (sig d) actual act) := by
  have order := actual_extreme_order (liveSigns d) oneSided actual
  have payload := signed_type_monotonicity d.input _ _ (order_join_left order)
  have result := signed_type_monotonicity d.output _ _ (order_flip (order_join_right order))
  exact .cons (.mono ⟨payload,Common.rowLe_refl _⟩)
    (.cons (.mono ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨result,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩,Common.rowLe_refl _⟩)
      (Env.same Γ))

theorem exact_operation_arm (d : Declaration Empty)
    (oneSided : ∀ j, (liveSigns d j).oneSided = true)
    (S : List SemanticSignature) (Γ : List (Binding s)) (act : Computation)
    (arm : Expr s) (out : Computation) :
    (∀ locals, Typing S (operation Γ (sig d) locals act) arm out) ↔
      Typing S (operation Γ (sig d) (oneAssignment d) act) arm out :=
  ⟨fun all => all _,fun typed locals =>
    typing_refines typed (operation_env_refines d oneSided S Γ act locals)⟩

theorem exact_handler_substitution (d : Declaration Empty)
    (oneSided : ∀ j, (liveSigns d j).oneSided = true)
    (S : List SemanticSignature) (Γ : List (Binding s))
    (op : Nat) (perm : Permission) (act ret arm : Expr s) (out : Computation)
    (found : S[op]? = some (sig d)) (allowed : perm.allows (sig d).key = true) :
    Typing S Γ (.handler perm op act ret arm) out ↔
      ∃ a b, Typing S Γ act a ∧ Typing S (returns Γ a) ret b ∧
        Comp.le Common.model (frame (sig d) a b) out ∧
        Typing S (operation Γ (sig d) (oneAssignment d) a) arm out := by
  refine (handler_common_target S Γ perm op act ret arm (sig d) out found allowed).trans ?_
  constructor
  · rintro ⟨a,b,ha,hb,frameLe,works⟩
    exact ⟨a,b,ha,hb,frameLe,(exact_operation_arm d oneSided S Γ a arm out).mp works⟩
  · rintro ⟨a,b,ha,hb,frameLe,works⟩
    exact ⟨a,b,ha,hb,frameLe,(exact_operation_arm d oneSided S Γ a arm out).mpr works⟩

end Yulang.I145.C696.Operation
