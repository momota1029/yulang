import Yulang.I146RootSelfDemandC700

/-! Relate an executable bare-self check and the actual existing
type-code constructors to the finite self-demand algebra. Checking
does not solve for, or invent, any result of a call. -/
namespace Yulang.I146.C700.SelfDemand

set_option maxHeartbeats 500000

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local (finMeet demand_eval callPair)
open Yulang.I146.C699.Local.ScalarLambda (binder formal)
open Yulang.I146.C699.Local.Seed.Transport (CapturedInput clamp)
open Yulang.I146.C699.Local.GroundScope (valCode)
open Yulang.I146.C700.BoolLedger (root root_reset decode_root_else)
open Yulang.I145.C696.Readback (codeSlots code_eval_agrees)
open Yulang.I145.C697.Emitter (eqTy eqRow eqTy_sound eqRow_sound)
open Yulang.I145.C697.Arrow (fnValue)
open Common (rowEmpty)

inductive Form where
  | bare
  | independent
  deriving DecidableEq, Repr

def classify (c : Code n) : Option Form :=
  if (eqTy c.ty (.var binder) && eqRow c.row (.var binder)) then some .bare else
  if !(codeSlots c).contains binder then some .independent else none

theorem classification_exact (s : Nat) (ρ : Port n → Computation) (x : Computation)
    (c : Code n) (k : Form) (found : classify c = some k) :
    valCode s (root ρ x) c =
      (match k with | .bare => CapturedInput.direct | .independent => .fixed (valCode s ρ c)).eval x := by
  unfold classify at found
  split at found
  · rename_i good
    obtain rfl := Option.some.inj found.symm
    have ⟨t,r⟩ := Bool.and_eq_true_iff.mp good
    change (c.ty.eval Common.model (decode s (root ρ x)),c.row.eval Common.model (decode s (root ρ x))) = _
    rw [eqTy_sound _ _ t,eqRow_sound _ _ r]
    rfl
  · split at found
    · rename_i absent
      obtain rfl := Option.some.inj found.symm
      have notSeen : binder ∉ codeSlots c := by simpa using absent
      exact code_eval_agrees _ _ _ (fun name mem => decode_root_else s ρ x name
        (fun same => notSeen (same ▸ mem)))
    · cases found

def authoredForms (ls : List (Call n)) : Option (List Form) :=
  ls.mapM fun call => classify call.input

def sourceUses (s : Nat) (ρ : Port n → Computation) :
    List (Call n) → List Form → Inputs
  | q::qs,.bare::ks => (.direct,ρ (.site q.site)) :: sourceUses s ρ qs ks
  | q::qs,.independent::ks => (.fixed (valCode s ρ q.input),ρ (.site q.site)) :: sourceUses s ρ qs ks
  | _,_ => []

theorem uses_matched (s : Nat) (ρ : Port n → Computation) (x : Computation)
    (ls : List (Call n)) (ks : List Form) (actual : authoredForms ls = some ks) :
    authoredUses x (sourceUses s ρ ls ks) = ls.map (callPair s (root ρ x)) := by
  induction ls generalizing ks with
  | nil =>
    unfold authoredForms at actual
    obtain rfl := Option.some.inj actual.symm
    rfl
  | cons c tail ih =>
    unfold authoredForms at actual
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at actual
    obtain ⟨form,a,forms,b,rfl⟩ := actual
    have tailOK := ih forms b
    have hd := classification_exact s ρ x c.input form a
    cases form with
    | bare =>
      change (x,ρ (.site c.site)) :: authoredUses x (sourceUses s ρ tail forms) =
        (valCode s (root ρ x) c.input,ρ (.site c.site)) :: tail.map (callPair s (root ρ x))
      exact (congrArg (fun y => (y,ρ (.site c.site)) :: authoredUses x (sourceUses s ρ tail forms)) hd.symm).trans
        (congrArg (List.cons (valCode s (root ρ x) c.input,ρ (.site c.site))) tailOK)
    | independent =>
      change (valCode s ρ c.input,ρ (.site c.site)) :: authoredUses x (sourceUses s ρ tail forms) =
        (valCode s (root ρ x) c.input,ρ (.site c.site)) :: tail.map (callPair s (root ρ x))
      exact (congrArg (fun y => (y,ρ (.site c.site)) :: authoredUses x (sourceUses s ρ tail forms)) hd.symm).trans
        (congrArg (List.cons (valCode s (root ρ x) c.input,ρ (.site c.site))) tailOK)

def rootCode (calls : List (Call n)) : Code n :=
  ⟨.inter (.var binder) (finMeet calls),.var binder⟩

def substituteRoot (calls : List (Call n)) (key : Name (Port n)) : Code n :=
  if key = binder then rootCode calls else .var key

def sealedRoot (calls : List (Call n)) (body : Code n) : Code n :=
  let d := rootCode calls
  let b := body.subst (substituteRoot calls)
  .pure (.arrow d.ty d.row b.ty b.row)

theorem root_code_matches (s : Nat) (ρ : Port n → Computation) (calls : List (Call n))
    (ks : List Form) (checked : authoredForms calls = some ks) :
    valCode s ρ (rootCode calls) = closeRoot (ρ .argument) (sourceUses s ρ calls ks) := by
  have up := uses_matched s ρ (ρ .argument) calls ks checked
  rw [root_reset] at up
  change (.inter (ρ .argument).1 ((finMeet calls).eval Common.model (decode s ρ)),(ρ .argument).2) =
    closeRoot (ρ .argument) (sourceUses s ρ calls ks)
  rw [demand_eval,← up]
  rfl

theorem sealed_root_matches (s : Nat) (ρ : Port n → Computation) (calls : List (Call n))
    (ks : List Form) (body : Code n) (checked : authoredForms calls = some ks) :
    valCode s ρ (sealedRoot calls body) =
      let d := closeRoot (ρ .argument) (sourceUses s ρ calls ks)
      fnValue d (valCode s (root ρ d) body) rowEmpty := by
  let d := closeRoot (ρ .argument) (sourceUses s ρ calls ks)
  have code := root_code_matches s ρ calls ks checked
  have fit (key : Name (Port n)) :
      valCode s ρ (substituteRoot calls key) = decode s (root ρ d) key := by
    by_cases eq : key = binder
    · subst key
      change valCode s ρ (if (binder : Name (Port n)) = binder then rootCode calls else .var binder) = d
      rw [ite_eq_left rfl]
      exact code
    · simp only [substituteRoot,eq,ite_false]
      rw [decode_root_else _ _ _ _ eq]
      rfl
  change fnValue (valCode s ρ (rootCode calls))
    ((body.subst (substituteRoot calls)).eval Common.model (decode s ρ)) rowEmpty =
    fnValue d (valCode s (root ρ d) body) rowEmpty
  rw [code,CompTerm.eval_subst]
  congr 2
  funext key
  exact fit key

end Yulang.I146.C700.SelfDemand
