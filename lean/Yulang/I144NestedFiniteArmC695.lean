import Yulang.I144NestedFiniteSeparationC695

namespace Yulang.I144.C695.NestedFinite
open C693.GenericFamily (Decl semantics)
open CommonEffectDeclarationInterpretation (interpret)
open CommonEffectRequestGeneration (Declaration Computation)
open CommonEffectRecursiveSource (Binding Typing SemanticSignature)
open Core.PresenceGeneration (TyTerm Comp)
open C690.HandlerComposition (operation returns)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open C690.Fragment (Program F)

def arrowExpr (x : TyTerm α) : TyTerm α := .arrow x .empty (.base .unit) .empty
def variableType : TyTerm (Empty ⊕ Fin 1) := .var (.inr 0)

def declaration : Declaration Empty :=
  ⟨1,83,[],arrowExpr (arrowExpr (.pair (.variant 0 variableType) (arrowExpr variableType))),.base .unit⟩

def decl : Decl 0 := C693.GroundSchema.declaration declaration
def sig := decl.interpret Fin.elim0
def arm : Resolved 1 := .var 0

theorem argument_actual (v : Fin 1 → Common.Ty) : sig.input v = t (v 0) := rfl

theorem arm_models (S : List SemanticSignature) (Γ : List (Binding 1))
    (act out : Computation) (v : Fin 1 → Common.Ty) :
    Typing S (operation Γ sig v act) arm.embed out ↔
      Comp.le Common.model (pure (t (v 0))) out :=
  Yulang.I143.C679.PurePairLet.mono_var rfl

theorem finite_checks_miss (S : List SemanticSignature) (Γ : List (Binding 1))
    (action : Computation) (samples : List (Fin 1 → Common.Ty)) :
    ∃ out, (∀ p ∈ samples, Typing S (operation Γ sig p action) arm.embed out) ∧
      ∃ q : Fin 1 → Common.Ty, ¬ Typing S (operation Γ sig q action) arm.embed out := by
  let ls := samples.map (fun x => x 0)
  obtain ⟨holds,k,wrong⟩ := no_finite_common_target_cover ls
  refine ⟨pure (target ls),?_,fun _ => tag k,?_⟩
  · intro p hit
    exact (arm_models S Γ action _ p).mpr ⟨holds _ (List.mem_map_of_mem hit),Common.rowLe_refl _⟩
  · intro inconsistent
    exact wrong ((arm_models S Γ action _ (fun _ => tag k)).mp inconsistent).1

theorem no_static_finite_cover (table : List (Decl 0)) :
    C694.FiniteCover.Cover table decl arm → False := by
  intro cover
  let samples := List.ofFn cover.sample
  let env : List (Binding 1) := []
  let action : Computation := pure scalar
  let S := semantics table Fin.elim0
  obtain ⟨out,known,l,missing⟩ := finite_checks_miss S env action samples
  apply missing
  apply (cover.iff_all Fin.elim0 env action out).mp
  intro j
  apply known (cover.sample j)
  exact List.mem_ofFn.mpr ⟨j,rfl⟩

def input : Input 1 :=
  ⟨[declaration],[],.handler .all 0 (.request 0 (.lam (.lit .unit))) (.var 0) arm⟩

def program : Program 1 1 := .ground input

def action : Computation :=
  (.base .unit,Common.rowJoin Common.rowEmpty (Common.rowJoin
    ((CommonSignedRows.commonAlgebra 1).head 83)
    (RowInference.keysRow (CommonSignedRows.commonAlgebra 1) [])))

theorem input_typed : ∃ out, Declarative input out := by
  let table := [sig]
  have q : Typing (scopes := 1) table [] (.lam (.lit .unit))
      (pure (t (.base .bool))) := .lam (a := pure (inner (.base .bool))) (.lit (comp_refl _)) (comp_refl _)
  have x : Typing (scopes := 1) table [] (.request 0 (.lam (.lit .unit))) action :=
    .request (signature := sig) (locals := fun _ => .base .bool) (payloadRow := Common.rowEmpty)
      rfl q (Common.subtype_refl _) (Common.rowLe_refl _)
  have r : Typing (scopes := 1) table (returns [] action) (.var 0) (pure scalar) :=
    .var rfl (.mono (comp_refl _))
  let each : (Fin sig.locals → Common.Ty) → Computation := fun l => pure (sig.input l)
  have ret : ∀ l, Typing table (operation [] sig l action) arm.embed (each l) :=
    fun l => .var rfl (.mono (comp_refl _))
  refine ⟨(.top,Common.rowJoin (CommonSignedRows.commonResidual [83] action.2)
    (Common.rowJoin Common.rowEmpty Common.rowEmpty)),?_⟩
  exact .handler (signature := sig) (operated := each) rfl rfl x r ret
    (fun _ => CommonEffectTypeNormalisation.subtype_top _) (fun _ => Common.rowLe_refl _)

theorem inside : F program := by decide

theorem unsupported : C694.ArrowPilot.supported input = false := by decide +kernel

theorem runtime_conditional_keeps (r : C690.Interface.Residual program)
    (actual : legacy program = .deferred r) :
    (run program).remaining = some r := by
  have guard : (C690.Fragment.test program && Yulang.I143.C687.LiteralCallReject.check input) = false := by decide
  have miss : C694.ArrowPilot.prepare input = none := by simp [C694.ArrowPilot.prepare,unsupported]
  change (run (Program.ground (n := 1) input)).remaining = some r
  rw [preserved_residual_from_actual input r actual guard miss]
  rfl

end Yulang.I144.C695.NestedFinite
