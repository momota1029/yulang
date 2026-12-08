import Yulang.I146MonomorphicClosureRunnerC699

/-! The actual AST modification from a monomorphic parameter to an
ordinary value let restores the two independent instances. The
conservative guard does not reject the original source as untypable. -/
namespace Yulang.I146.C699.Local.Monomorphic

open Core.PresenceGeneration (Comp TyTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding Expr)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port CallArrows conjunction finite_local_call_saturation)
open Yulang.I146.C699.Local (resPair resPair_mono)
open Yulang.I145.C697.Arrow (fnValue evalRows arrow_le fixed_function)
open Yulang.I145.C696.Readback.Escaping (IdBinding idValue mono_id poly_id)
open Yulang.I145.C696.Readback.RecordGap (lambda_pure)
open Yulang.I144.C690.LetComposition (Minimum)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open Common (rowEmpty rowJoin)

def throughValueLet : Input 1 :=
  ⟨[],[],.lam (.pair (.letE ident twiceBody) (.app (.var 0) (.lit .unit)))⟩

def scalars : Computation := (Common.pair (.base .int) (.base .bool),rowEmpty)

theorem old_bad_never_exposed :
    restrictedDisplay (Program.ground (n := 1) bad) = none := rfl

theorem id_application_floor (Γ : List (Binding 1)) (slot : Binding 1) (idLike : IdBinding [] slot)
    (b : Inference.Base) (out : Computation) (t : Typing [] (slot::Γ) (.app (.var 0) (.lit b)) out) :
    Comp.le Common.model (scalar b) out := by
  obtain ⟨a,c,r,fn,arg,check⟩ := (Typing.app_iff _ _ _ _ _).mp t
  obtain ⟨slot',lookup,h⟩ := (Typing.var_iff _ _ _ _).mp fn
  have eq : slot' = slot := Option.some.inj lookup.symm
  subst slot'
  obtain ⟨x,upper⟩ := idLike _ h
  have invocation := (fixed_function x x (scalar b) out rowEmpty).mp
    ⟨a,c,r,upper,(Typing.lit_iff _ _ _ _).mp arg,check⟩
  exact le_trans _ x _ invocation.1 ⟨invocation.2.1,fun p hx => invocation.2.2 p (.inr hx)⟩

theorem two_calls_floor (Γ : List (Binding 1)) (slot : Binding 1) (idLike : IdBinding [] slot)
    (out : Computation) (t : Typing [] (slot::Γ) twiceBody.embed out) :
    Comp.le Common.model scalars out := by
  have t0 : Typing [] (slot::Γ) (.pair (.app (.var 0) (.lit .int)) (.app (.var 0) (.lit .bool))) out := t
  obtain ⟨l,r,lt,rt,up⟩ := (Typing.pair_iff _ _ _ _ _).mp t0
  have lo := id_application_floor Γ slot idLike .int _ lt
  have hi := id_application_floor Γ slot idLike .bool _ rt
  exact le_trans _ (Common.pair l.1 r.1,rowJoin l.2 r.2) _
    ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨lo.1,hi.1⟩,Common.rowEmpty_le _⟩ up

theorem id_value_in_context (Γ : List (Binding 1)) (x : Computation) :
    Typing [] Γ ident.embed (idValue x) :=
  .lam (.var rfl (.mono (comp_refl _))) (comp_refl _)

theorem let_calls_minimum (Γ : List (Binding 1)) :
    Minimum [] Γ (.letE ident.embed twiceBody.embed) scalars := by
  intro out
  constructor
  · intro t
    cases t with
    | letValue test typed body =>
      exact two_calls_floor Γ _ (poly_id [] Γ) out body
    | letComputed typed body upper =>
      have pureTyped := lambda_pure typed
      have minimum := two_calls_floor Γ _ (mono_id [] Γ _ pureTyped) _ body
      exact ⟨Common.subtype_trans minimum.1 upper.1,Common.rowEmpty_le _⟩
  · intro below
    have call (b : Inference.Base) :
        Typing [] (.poly ident.embed Γ :: Γ) (.app (.var 0) (.lit b)) (scalar b) :=
      .app (a := scalar b) (b := scalar b) (ef := rowEmpty)
        (.var rfl (.poly (id_value_in_context Γ (scalar b)) (Common.rowLe_refl _)))
        (.lit (comp_refl _)) ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩
    apply Typing.letValue (a := (idValue (scalar .unit)).1) rfl (id_value_in_context Γ (scalar .unit))
    exact .pair (call .int) (call .bool) ⟨below.1,fun j h => h.elim False.elim False.elim⟩

def goodCode (site : Nat) : Draft 1 :=
  let result : Name (Port 1) := .param (.site site)
  let cap : Name (Port 1) := .param .argument
  let pair : TyTerm (Name (Port 1)) := .pair (.base .int) (.base .bool)
  let domain : TyTerm (Name (Port 1)) := .inter (.arrow (.base .unit) .empty (.var result) (.var result)) .top
  ⟨[],.pure (.arrow domain (.var cap) (.pair pair (.var result)) (.join (.var cap) (.var result)))⟩

theorem same_results_with_let : restrictedDraft (Program.ground (n := 1) throughValueLet) = some (goodCode 1) := rfl

def pairFloor (r : Computation) (e : Common.Row) : Computation :=
  (Common.pair scalars.1 r.1,rowJoin e r.2)

theorem let_source_exact (out : Computation) :
    Declarative throughValueLet out ↔ ∃ r e, Comp.le Common.model
      (fnValue (conjunction (CallArrows [(scalar .unit,r)]),e) (pairFloor r e) rowEmpty) out := by
  change Typing [] [] (.lam (.pair (.letE ident.embed twiceBody.embed) (.app (.var 0) (.lit .unit)))) out ↔ _
  rw [Typing.lam_iff]
  let needs (r : Computation) := [(scalar .unit,r)]
  refine Iff.trans (b := (∃ (r x : Computation),
    (∀ t ∈ CallArrows (needs r), Common.Subtype x.1 t) ∧
      Comp.le Common.model (fnValue x (pairFloor r x.2) rowEmpty) out)) ?_
      (finite_local_call_saturation needs pairFloor out)
  have pairEq (r : Computation) (e : Common.Row) : resPair scalars (evalRows e r) = pairFloor r e := by
    change (Common.pair scalars.1 r.1,rowJoin rowEmpty (rowJoin e r.2)) = _
    rw [Yulang.I145.C697.Emitter.join_empty_left]
    rfl
  constructor
  · rintro ⟨f,ret,body,upper⟩
    obtain ⟨l,r,tl,tr,done⟩ := (Typing.pair_iff _ _ _ _ _).mp body
    have left := (let_calls_minimum [.mono f] _).mp tl
    obtain ⟨w,apps,wR⟩ := (exact_call_shape (fun _ => mono_var (i:=0) (v:=f) rfl)
      (fun o => Typing.lit_iff _ _ _ o) r).mp tr
    refine ⟨w,f,?_,?_⟩
    · intro t ht
      have same : t = Comp.arrow Common.model (scalar .unit) w := List.mem_singleton.mp ht
      exact same.symm ▸ apps
    · have bodyBound := le_trans _ (resPair l r) _ (resPair_mono left wR) done
      have replaced : Comp.le Common.model (pairFloor w f.2) ret := by
        rw [← pairEq w f.2]
        exact bodyBound
      exact le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,replaced,Common.rowLe_refl _⟩) upper
  · rintro ⟨r,f,clauses,upper⟩
    have l := (let_calls_minimum [.mono f] _).mpr (comp_refl _)
    have right : Typing (scopes := 1) [] [.mono f] (.app (.var 0) (.lit .unit)) (evalRows f.2 r) :=
      (exact_call_shape (fun _ => mono_var (i:=0) (v:=f) rfl)
        (fun o => Typing.lit_iff _ _ _ o) _).mpr ⟨r,clauses _ List.mem_cons_self,comp_refl _⟩
    refine ⟨f,pairFloor r f.2,.pair l right ?_,upper⟩
    change Comp.le Common.model (resPair scalars (evalRows f.2 r)) (pairFloor r f.2)
    rw [pairEq r f.2]
    exact comp_refl _

theorem checked_distinguishes_value_let_from_lambda_parameter :
    ∃ rd : Readback (Port 1), restrictedDisplay (Program.ground (n := 1) throughValueLet) = some rd ∧
      ∀ out, Declarative throughValueLet out ↔ ∃ ρ, rd.Up 1 ρ out := by
  have h : ∃ candidate, checked (goodCode 1).allowed (goodCode 1).code = some candidate := ⟨_,rfl⟩
  obtain ⟨rd,visible⟩ := h
  refine ⟨rd,by simp [restrictedDisplay,same_results_with_let,visible],fun out => ?_⟩
  have model := (checked_contract _ _ _ visible).2.2
  refine (let_source_exact out).trans ?_
  constructor
  · rintro ⟨r,e,h⟩
    let ρ : Port 1 → Computation
      | .site 1 => r
      | .argument => (.bottom,e)
      | _ => scalar .unit
    exact ⟨ρ,(model 1 ρ out).mpr h⟩
  · rintro ⟨ρ,h⟩
    exact ⟨ρ (.site 1),(ρ .argument).2,(model 1 ρ out).mp h⟩

theorem both_code_preserved :
    restrictedDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.both) =
      Yulang.I146.C699.Local.correlatedDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.both) := by
  have built : ∃ d, restrictedDraft (Program.ground (n := 1) Yulang.I144.C690.Controls.both) = some d ∧
    Yulang.I146.C699.Local.correlatedDraft (Program.ground (n := 1) Yulang.I144.C690.Controls.both) = some d := ⟨_,rfl,rfl⟩
  obtain ⟨d,newRan,oldRan⟩ := built
  simp [restrictedDisplay,Yulang.I146.C699.Local.correlatedDisplay,newRan,oldRan]

theorem returned_correlated_lambda_preserved :
    restrictedDisplay (Program.ground (n := 1) Yulang.I146.C699.Local.escapingReturning) =
      Yulang.I146.C699.Local.correlatedDisplay (Program.ground (n := 1) Yulang.I146.C699.Local.escapingReturning) := by
  have built : ∃ d, restrictedDraft (Program.ground (n := 1) Yulang.I146.C699.Local.escapingReturning) = some d ∧
    Yulang.I146.C699.Local.correlatedDraft (Program.ground (n := 1) Yulang.I146.C699.Local.escapingReturning) = some d := ⟨_,rfl,rfl⟩
  obtain ⟨d,newRan,oldRan⟩ := built
  simp [restrictedDisplay,Yulang.I146.C699.Local.correlatedDisplay,newRan,oldRan]

theorem family_unchanged (i : Yulang.I143.C689.SymbolicEntry.Input n) :
    restrictedDisplay (Program.family (s := s) i) =
      Yulang.I146.C699.Local.correlatedDisplay (Program.family (s := s) i) := rfl

#guard (restrictedDisplay (Program.ground (n := 1) bad)).isNone
#guard (restrictedDisplay (Program.ground (n := 1) throughValueLet)).isSome
#guard (restrictedDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.both)).isSome
#guard (restrictedDisplay (Program.ground (n := 1) Yulang.I146.C699.Local.escapingReturning)).isSome

end Yulang.I146.C699.Local.Monomorphic
