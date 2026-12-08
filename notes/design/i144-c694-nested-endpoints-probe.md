# C694 design probe: two global endpoints fail under nested arrows

Write (E(X)=(X, X\to \mathrm{Unit})) and (A(Y)=Y\to \mathrm{Unit}), with the same pure rows. Let (T(X)=A(A(E(X)))). The fixed target (T(\mathrm{Top})\cup T(\mathrm{Bottom})) accepts the two endpoint arms returning the authored payload, but not the corresponding Bool arm. The checked statement quantifies over every capture environment, signature list and action computation; it is about a common target for the same resolved arm, not solver output from a different program. The proof uses one finite arrow-argument observation comparing the actual encoded Bool payload with either endpoint. It does not refute some other finite set of samples or assert a general impossibility result.

The source below is a focused reproducer (Git blob d325aa5276c32bdf260000f065348d2f8da72fa0). Its two axiom queries list only propext and Quot.sound. It is not installed in the compiler or counted among the aggregate modules.

```lean
import Yulang.I144ArrowMeetBoundaryC694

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
```
