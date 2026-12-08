import Yulang.I147CapturedThunkScopeC704
import Yulang.I147ValueLetScopeC704

/-! Source-only dispatch and one proof-carrying public choice.
Scope membership never consults any of the observed public choices.
A choice is produced inside the run from a checked public readback,
never supplied by a caller. The finite thunk adapter uses a one-centre
print namespace, but its ground statement has no symbolic centres. -/
namespace Yulang.I147.C704

open Yulang.I142.C677 (Input)
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed Valuation Scheme)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C703

def lexicalScope : {s : Nat} → Input s → Bool
  | 1,i => (ThunkScope.readInput i).isSome || (Source.decodeValueLet i).isSome
  | _,_ => false

/-- Only public written context types. Open width markers can occur
in the older internal syntax but cannot serve as a public field. -/
def scalarPublicScope (i : Input s) : Bool :=
  scalarScope i && i.context.all (fun d => Yulang.I145.C697.Surface.checkTy d.value)

def selectable (p : Program s n) : Bool :=
  match p with
  | .ground i => ResumePilot.admittedScope (.ground (n := n) i) || scalarPublicScope i || lexicalScope i
  | .family i => ResumePilot.admittedScope (Program.family (s := s) i) || Source.familyScope i

structure Choice (p : Program s n) where
  scheme : Scheme p
  exact : ∀ (v : Valuation p) (out : Computation), Typed p v out ↔ scheme.Up v out

def Public.choice {p : Program s n} (rd : Public p) : Choice p :=
  ⟨rd.scheme,rd.scheme_exact⟩

def groundChoiceAtAnyPortCount {i : Input s} (r : Public (Program.ground (n := 1) i)) :
    Choice (Program.ground (n := n) i) :=
  let old := r.scheme
  let transferred : Scheme (Program.ground (n := n) i) :=
    { form := .packed, Params := old.Params,
      instantiate := fun v p => old.instantiate v p,
      sound := fun v p => old.sound v p }
  ⟨transferred,fun v out => r.scheme_exact v out⟩

def checkedLexical : {s n : Nat} → (i : Input s) → Option (Choice (Program.ground (n := n) i))
  | 1,_,i =>
    match ThunkScope.readInput i with
    | some p => (ThunkScope.read i p).map groundChoiceAtAnyPortCount
    | none =>
      (Source.decodeValueLet i).bind (fun w => (Source.readyValueLet i w).map Public.choice)
  | _,_,_ => none

def checkedChoice : (p : Program s n) → Option (Choice p)
  | .ground i =>
    if data : ResumePilot.admittedScope (.ground (n := n) i) = true then
      (priorRead _ data).map Public.choice
    else if scalarPublicScope i then (scalarRead i).map Public.choice
    else checkedLexical i
  | .family i =>
    if prior : ResumePilot.admittedScope (Program.family (s := s) i) = true then
      (priorRead _ prior).map Public.choice
    else
      (Source.decodeFamily i).bind (fun f => (Source.readyFamily i f).map Public.choice)

theorem actual_chosen_scheme_has_no_extra_or_missing_models
    (p : Program s n) (c : Choice p) (_found : checkedChoice p = some c)
    (v : Valuation p) (out : Computation) : Typed p v out ↔ c.scheme.Up v out :=
  c.exact v out

theorem an_undecoded_value_let_does_not_call_any_older_fallback
    (i : Input 1) (noThunk : ThunkScope.readInput i = none) (noLet : Source.decodeValueLet i = none) :
    checkedLexical (n := n) i = none := by simp [checkedLexical,noThunk,noLet]

end Yulang.I147.C704
