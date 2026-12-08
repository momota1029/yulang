import Yulang.I146LocalCallBinderC698

/-! Exact source rule for a declaration exposing one identical local
type at its two ends. The local remains genuinely quantified during
handler typing; only a *request* chooses an instance at its payload. -/
namespace Yulang.I146.C698.Shared.Assembly.Ground

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Declaration Computation)
open CommonEffectRecursiveSource (Typing Binding Expr SemanticSignature)
open Yulang.I144.C690.LetComposition (Minimum)
open Yulang.I145.C697.ActionScope (join_down)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I146.C698.Shared.IR (RowIR)
open Common (rowJoin)
open CommonSignedRows (commonAlgebra)

theorem relay_bool_names (d : Declaration Empty) (isRelay : relay d = true) :
    ∃ u : Fin d.locals, d.input = .var (.inr u) ∧ d.output = .var (.inr u) := by
  unfold relay at isRelay
  have matching := (Bool.and_eq_true_iff.mp isRelay).2
  split at matching
  · rename_i _ _ a b atA atB
    have eq : a = b := eq_of_beq matching
    exact ⟨a,atA,eq ▸ atB⟩
  · cases matching

def rawEffects (s : Nat) (d : SemanticSignature) : Common.Row :=
  rowJoin ((commonAlgebra s).head d.key) (RowInference.keysRow (commonAlgebra s) d.extra)

theorem request_of_relay (S : List SemanticSignature) (Γ : List (Binding s))
    (op : Nat) (d : SemanticSignature) (found : S[op]? = some d)
    (i : Fin d.locals) (maps : ∀ locals, d.input locals = locals i ∧ d.output locals = locals i)
    (x : Expr s) (min : Computation) (smallest : Minimum S Γ x min) (out : Computation) :
    Typing S Γ (.request op x) out ↔
      Comp.le Common.model (min.1,rowJoin min.2 (rawEffects s d)) out := by
  rw [Typing.request_iff]
  constructor
  · rintro ⟨signature,hit,locals,row,payload,value,upper⟩
    have e : signature = d := Option.some.inj (hit.symm.trans found)
    subst signature
    have p := (smallest _).mp payload
    have law := maps locals
    refine ⟨Common.subtype_trans ?_ value,fun j h => upper j (join_down p.2 (Common.rowLe_refl _) j h)⟩
    exact law.2.symm ▸ law.1 ▸ p.1
  · intro below
    let locals : Fin d.locals → Common.Ty := fun _ => min.1
    have atInput : d.input locals = min.1 := (maps locals).1
    have atOutput : d.output locals = min.1 := (maps locals).2
    exact ⟨d,found,locals,min.2,(smallest _).mpr (atInput.symm ▸ comp_refl _),
      atOutput ▸ below.1,below.2⟩

theorem authored_relay_request (table : List (Declaration Empty))
    (Γ : List (Binding s)) (op : Nat) (decl : Declaration Empty) (found : table[op]? = some decl)
    (eligible : relay decl = true) (x : Expr s) (min : Computation)
    (smallest : Minimum (CommonEffectDeclarationInterpretation.interpretAll Empty.elim table) Γ x min)
    (out : Computation) :
    Typing (CommonEffectDeclarationInterpretation.interpretAll Empty.elim table) Γ (.request op x) out ↔
      Comp.le Common.model
        (min.1,rowJoin min.2 (rawEffects s (CommonEffectDeclarationInterpretation.interpret Empty.elim decl))) out := by
  obtain ⟨i,ii,oo⟩ := relay_bool_names decl eligible
  let d := CommonEffectDeclarationInterpretation.interpret Empty.elim decl
  have lookup : (CommonEffectDeclarationInterpretation.interpretAll Empty.elim table)[op]? = some d := by
    rw [CommonEffectDeclarationInterpretation.lookup_interpretAll,found]
    rfl
  refine request_of_relay _ _ op d lookup i (fun locals => ?_) x min smallest out
  constructor
  · change decl.input.eval Common.model (CommonEffectRequestGeneration.localEnv Empty.elim locals) = _
    rw [ii]
    rfl
  · change decl.output.eval Common.model (CommonEffectRequestGeneration.localEnv Empty.elim locals) = _
    rw [oo]
    rfl

end Yulang.I146.C698.Shared.Assembly.Ground
