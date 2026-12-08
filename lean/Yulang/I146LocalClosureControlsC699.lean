import Yulang.I146HigherLocalLedgerC699

/-! Retire C698's actual open-call coverage failure. The closed code is
built from the changed resolved AST, then compared against an independent
source derivation at every result. C698's negative test stays negative. -/
namespace Yulang.I146.C699.Local

open Core.PresenceGeneration (Comp CompTerm RowTerm TyTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding Expr)
open Yulang.I142.C677 (Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port discardedOpenCall discardedBad discardedGood discarded
  local_call_obligation_inhabited CallArrows conjunction finite_local_call_saturation
  unused_value_with_body_models auditedDisplay)
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Yulang.I144.C690.BindingConstructors (lambda_scheme)
open Yulang.I143.C679.PurePairLet (mono_var)
open Common (rowEmpty)
open Yulang.I143.C679.LetEta (comp_refl)

def u : Computation := (.base .unit,rowEmpty)
def localRhs : Expr 1 := .lam (.app (.var 0) (.lit .unit))
def outerCall : Expr 1 := .app (.var 1) (.lit .unit)

theorem ignored_lambda_does_not_erase_its_check (f out : Computation) :
    Typing [] [.mono f] (.letE localRhs outerCall) out ↔
      ∃ r, Common.Subtype f.1 (Comp.arrow Common.model u r) ∧
        Comp.le Common.model (evalRows f.2 r) out := by
  have rhsOk : ∃ r, Typing [] [.mono f] localRhs r := by
    refine ⟨_,local_call_obligation_inhabited [] [.mono f] (.lit .unit) u
      (fun _ o => Typing.lit_iff _ _ _ o) u rowEmpty⟩
  have front := unused_value_with_body_models [] [.mono f] localRhs outerCall rfl
    (Yulang.I144.C690.LetComposition.lambda_purifies _ _ _) rhsOk out
  exact front.trans (exact_call_shape (fun _ => mono_var (v := f) (i := 1) rfl)
    (fun _ => Typing.lit_iff _ _ _ _) out)

def collapsed (r : Computation) (e : Common.Row) : Computation :=
  fnValue (conjunction (CallArrows [(u,r)]),e) (evalRows e r) rowEmpty

theorem open_call_source_exact (out : Computation) :
    Declarative discardedOpenCall out ↔ ∃ r e, Comp.le Common.model (collapsed r e) out := by
  change Typing [] [] (.lam (.letE localRhs outerCall)) out ↔ _
  rw [Typing.lam_iff]
  let needs (r : Computation) := [(u,r)]
  let returnBody (r : Computation) (e : Common.Row) := evalRows e r
  refine Iff.trans (b := (∃ (r x : Computation),
    (∀ arrow ∈ CallArrows (needs r), Common.Subtype x.1 arrow) ∧
      Comp.le Common.model (fnValue x (returnBody r x.2) rowEmpty) out)) ?_
      (finite_local_call_saturation needs returnBody out)
  constructor
  · rintro ⟨a,b,body,result⟩
    obtain ⟨r,calls,bound⟩ := (ignored_lambda_does_not_erase_its_check a b).mp body
    refine ⟨r,a,?_ ,Yulang.I144.C690.FamilySemantics.le_trans _ _ _
      ((Yulang.I145.C697.Arrow.arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,bound,Common.rowLe_refl _⟩) result⟩
    intro t ht
    have atArrow : t = Comp.arrow Common.model u r := List.mem_singleton.mp ht
    subst t
    exact calls
  · rintro ⟨r,a,needs,bound⟩
    refine ⟨a,returnBody r a.2,(ignored_lambda_does_not_erase_its_check a _).mpr ⟨r,?_,comp_refl _⟩,bound⟩
    exact needs _ List.mem_cons_self

def observedOpenCall : Draft 1 :=
  let result : Name (Port 1) := .param (.site 2)
  let cap : Name (Port 1) := .param .argument
  let domain : TyTerm (Name (Port 1)) := .inter (.arrow (.base .unit) .empty (.var result) (.var result)) .top
  ⟨[],.pure (.arrow domain (.var cap) (.var result) (.join (.var cap) (.var result)))⟩

theorem open_call_actual_draft :
    continuationDraft (Program.ground (n := 1) discardedOpenCall) = some observedOpenCall := rfl

theorem open_call_result_models (ρ : Port 1 → Computation) :
    observedOpenCall.code.eval Common.model (decode 1 ρ) = collapsed (ρ (.site 2)) (ρ .argument).2 := rfl

theorem open_call_exact_checked :
    ∃ rd : Readback (Port 1),
      continuationDisplay (Program.ground (n := 1) discardedOpenCall) = some rd ∧
      ∀ out, Declarative discardedOpenCall out ↔ ∃ p, rd.Up 1 p out := by
  have c : ∃ rd, checked observedOpenCall.allowed observedOpenCall.code = some rd := ⟨_,rfl⟩
  obtain ⟨rd,checkedOut⟩ := c
  have meaning := (checked_contract _ _ rd checkedOut).2.2
  refine ⟨rd,by simp [continuationDisplay,open_call_actual_draft,checkedOut],fun out => ?_⟩
  refine (open_call_source_exact out).trans ?_
  constructor
  · rintro ⟨r,e,h⟩
    let ρ : Port 1 → Computation
      | .site 2 => r
      | .argument => (.bottom,e)
      | _ => u
    refine ⟨ρ,(meaning 1 ρ out).mpr ?_⟩
    rw [open_call_result_models]
    exact h
  · rintro ⟨ρ,h⟩
    have ok := (meaning 1 ρ out).mp h
    rw [open_call_result_models] at ok
    exact ⟨_,_,ok⟩

theorem both_preserves_two_locals_and_capture :
    continuationDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.both) =
      auditedDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.both) := rfl

theorem negative_closure_still_unselected :
    continuationDisplay (Program.ground (n := 1) discardedBad) = none := rfl

theorem ordinary_family_unchanged (i : Yulang.I143.C689.SymbolicEntry.Input n) :
    continuationDisplay (Program.family (s := s) i) = auditedDisplay (Program.family (s := s) i) := rfl

def stillDependent := discarded (.app (.var 0) (.var 0))

theorem still_dependent_case_defers :
    continuationDisplay (Program.ground (n := 1) stillDependent) = none := rfl

#guard (continuationDisplay (Program.ground (n := 1) discardedOpenCall)).isSome
#guard (continuationDisplay (Program.ground (n := 1) discardedBad)).isNone
#guard (continuationDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.both)).isSome
#guard (continuationDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.echo)).isSome
#guard (continuationDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.strip)).isSome
#guard (continuationDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.strip2)).isSome
#guard (continuationDisplay (Program.family (s := 1) Yulang.I144.C690.Controls.send)).isSome
#guard (continuationDisplay (Program.family (s := 1) Yulang.I144.C693.Structural.RecordGap.raw)).isSome
#guard (continuationDisplay (Program.family (s := 1) Yulang.I144.C692.PolyControls.escapingInput)).isSome
#guard (continuationDisplay (Program.family (s := 1) Yulang.I146.C698.Shared.Assembly.explicitStop)).isSome

end Yulang.I146.C699.Local
