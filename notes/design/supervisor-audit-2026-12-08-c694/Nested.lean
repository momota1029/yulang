import Yulang.I144ArrowMeetBoundaryC694

/-! The first namespace replays the collaborator's C694 nested-endpoint probe
from notes/design/i144-c694-nested-endpoints-probe.md. The second embeds its
arm in a whole independently typed F program. -/

namespace Yulang.I144.C694.NestedProbe
open CommonFinite
open RepresentativeObstruction (encode)

def outer (t : Common.Ty) : Common.Ty :=
  Common.arrow t Common.rowEmpty (.base .unit) Common.rowEmpty

def testEnv : Environment Common.Row :=
  ⟨fun _ => Common.observeTy 3 (encode (.base .bool)),fun _ => []⟩

def topEnv : Environment Common.Row :=
  ⟨fun _ => .top,fun _ => []⟩

theorem nothing_below_both_outputs :
    ¬ Common.Subtype (.inter (outer (encode .top)) (outer (encode .bottom)))
      (outer (encode (.base .bool))) := by
  intro wrong
  let q : Observation Common.Row := .arrowArgument 0
  have good : ProbeAt Common.rowLe 5 testEnv
      (Common.observeTy 4 (outer (encode (.base .bool)))) q := by
    change ∀ env obs, ProbeAt Common.rowLe 4 env (Common.observeTy 3 (encode (.base .bool))) obs →
      ProbeAt Common.rowLe 4 env (Common.observeTy 3 (encode (.base .bool))) obs
    intro _ _ h
    exact h
  have accepted := (producerLe_iff_probe _ _).mp (wrong 4) 5 testEnv q good
  change ((∀ env obs, ProbeAt Common.rowLe 4 env (Common.observeTy 3 (encode .top)) obs →
      ProbeAt Common.rowLe 4 env (Common.observeTy 3 (encode (.base .bool))) obs) ∨
    ∀ env obs, ProbeAt Common.rowLe 4 env (Common.observeTy 3 (encode .bottom)) obs →
      ProbeAt Common.rowLe 4 env (Common.observeTy 3 (encode (.base .bool))) obs) at accepted
  rcases accepted with top | bottom
  · have bb := top topEnv (.pairLast (.arrowArgument 0)) (by
      simp [ProbeAt,ProbeStep,MaskedProbeStep,Common.observeTy,CommonSyntax.observe,
        CommonSyntax.Layer.evalAt,CommonSyntax.graph,Common.pair,Common.arrow,encode,topEnv])
    simp [ProbeAt,ProbeStep,MaskedProbeStep,Common.observeTy,CommonSyntax.observe,
        CommonSyntax.Layer.evalAt,CommonSyntax.graph,Common.pair,Common.arrow,encode,topEnv] at bb
    exact bb topEnv (.base .bool) rfl
  · have bb := bottom topEnv (.pairFirst (.base .int)) (by
      simp [ProbeAt,ProbeStep,MaskedProbeStep,Common.observeTy,CommonSyntax.observe,
        CommonSyntax.Layer.evalAt,CommonSyntax.graph,Common.pair,Common.arrow,encode,topEnv])
    simp [ProbeAt,ProbeStep,MaskedProbeStep,Common.observeTy,CommonSyntax.observe,
        CommonSyntax.Layer.evalAt,CommonSyntax.graph,Common.pair,Common.arrow,encode,topEnv] at bb

theorem two_global_extrema_not_enough_for_nested_arrows :
    ¬ Common.Subtype (outer (outer (encode (.base .bool))))
      (.union (outer (outer (encode .top))) (outer (outer (encode .bottom)))) := by
  intro below
  have h := Common.subtype_trans below
    (ArrowCover.arrow_union_factor (outer (encode .top)) (.base .unit)
      (outer (encode .bottom)) (.base .unit) Common.rowEmpty Common.rowEmpty).1
  exact nothing_below_both_outputs
    ((Common.common_arrow_iff _ _ _ _ _ _ _ _).mp h).1

open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Declaration Computation)
open CommonEffectDeclarationInterpretation (interpret)
open CommonEffectRecursiveSource (Binding Typing Expr SemanticSignature)
open Yulang.I143.C679.LetEta (pure comp_refl)
open C690.HandlerComposition (operation)

def inner (t : TyTerm α) : TyTerm α := .arrow t .empty (.base .unit) .empty
def g (x : TyTerm α) : TyTerm α := .pair x (inner x)
def param : TyTerm (Empty ⊕ Fin 1) := .var (.inr 0)
def decl : Declaration Empty := ⟨1,82,[],inner (inner (g param)),.base .unit⟩
def semantics := interpret Empty.elim decl

def target : Computation :=
  pure (.union (outer (outer (encode .top))) (outer (outer (encode .bottom))))

theorem endpoint_checks_not_universal (S : List SemanticSignature) (Γ : List (Binding 1))
    (action : Computation) :
    Typing S (operation Γ semantics (fun _ => .top) action) (.var 0) target ∧
    Typing S (operation Γ semantics (fun _ => .bottom) action) (.var 0) target ∧
    ¬ Typing S (operation Γ semantics (fun _ => .base .bool) action) (.var 0) target := by
  refine ⟨.var rfl (.mono ⟨fun _ => producerLe_union_left _ _,Common.rowLe_refl _⟩),
    .var rfl (.mono ⟨fun _ => producerLe_union_right _ _,Common.rowLe_refl _⟩),?_⟩
  intro mid
  have narrowed := (Yulang.I143.C679.PurePairLet.mono_var (sig := S)
    (Γ := operation Γ semantics (fun _ => .base .bool) action) (i := 0)
    (v := pure (outer (outer (encode (.base .bool))))) rfl).mp mid
  exact two_global_extrema_not_enough_for_nested_arrows narrowed.1

#print axioms two_global_extrema_not_enough_for_nested_arrows
#print axioms endpoint_checks_not_universal
end Yulang.I144.C694.NestedProbe

namespace Yulang.SupervisorAuditC694.Nested

open I144.C694.NestedProbe (decl semantics outer target endpoint_checks_not_universal)
open I144.C694.RepresentativeObstruction (encode)
open I144.C690.Fragment (Program F)
open I144.C690.HandlerComposition (operation returns)
open I141.C675 (Resolved)
open I142.C677 (Input Declarative)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open I143.C679.LetEta (pure comp_refl)

def input : Input 1 :=
  ⟨[decl], [], .handler .all 0 (.request 0 (.lam (.lit .unit))) (.lam (.lit .unit)) (.var 0)⟩

def program : Program 1 1 := .ground input

example : F program := by decide
example : input.Admissible := ⟨rfl, by decide⟩

/-- The endpoint arm in the collaborator's probe occurs in an admissible,
typable program that the frozen fragment admits. -/
theorem program_typed : ∃ out, Declarative input out := by
  let S := [semantics]
  let action : Computation := (.base .unit, Common.rowJoin Common.rowEmpty
    (Common.rowJoin ((CommonSignedRows.commonAlgebra 1).head 82)
      (RowInference.keysRow (CommonSignedRows.commonAlgebra 1) [])))
  have arg : Typing (scopes := 1) S [] (.lam (.lit .unit))
      (pure (outer (outer (encode (.base .bool))))) :=
    .lam (a := pure (outer (encode (.base .bool)))) (.lit (comp_refl _)) (comp_refl _)
  have act : Typing (scopes := 1) S [] (.request 0 (.lam (.lit .unit))) action :=
    .request (signature := semantics) (locals := fun _ => .base .bool) (payloadRow := Common.rowEmpty)
      rfl arg (Common.subtype_refl _) (Common.rowLe_refl _)
  let ordinary := pure (outer (outer (encode .top)))
  have ret : Typing (scopes := 1) S (returns [] action) (.lam (.lit .unit)) ordinary :=
    .lam (a := pure (outer (encode .top))) (.lit (comp_refl _)) (comp_refl _)
  let each : (Fin semantics.locals → Common.Ty) → Computation :=
    fun l => pure (semantics.input l)
  have arm : ∀ l, Typing (scopes := 1) S (operation [] semantics l action) (.var 0) (each l) :=
    fun l => .var rfl (.mono (comp_refl _))
  refine ⟨(.top, Common.rowJoin (CommonSignedRows.commonResidual [82] action.2)
    (Common.rowJoin Common.rowEmpty Common.rowEmpty)), ?_⟩
  exact .handler (signature := semantics) (operated := each) rfl rfl act ret arm
    (fun _ => CommonEffectTypeNormalisation.subtype_top _) (fun _ => Common.rowLe_refl _)

/-- The common target accepted by both endpoint arms fails for the whole handler. -/
theorem endpoint_target_not_typed : ¬ Declarative input target := by
  intro typing
  change Typing [semantics] [] _ target at typing
  obtain ⟨sig, found, _, action, _, _, _, checks⟩ :=
    (Typing.handler_iff _ _ _ _ _ _ _ _).mp typing
  have eq : semantics = sig := Option.some.inj found
  subst sig
  obtain ⟨result, arm, value, row⟩ := checks (fun _ => .base .bool)
  have mid := I143.C687.Subsumption.typing arm ⟨((Common.common_union_is_join _ _ _).mp value).2,
    fun p seen => row p (Or.inr (Or.inr seen))⟩
  exact (endpoint_checks_not_universal [semantics] [] action).2.2 mid

#print axioms program_typed
#print axioms endpoint_target_not_typed

end Yulang.SupervisorAuditC694.Nested
