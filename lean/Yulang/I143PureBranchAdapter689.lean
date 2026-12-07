import Yulang.I143NotJustLeastWitness689
import Yulang.I143StripModels689

/-! Source-backed scoped adapter for the strip2 control. Only a literal
pure Boolean guard and two identical certified actions are erased; the
existing legacy resume is still called on the reconstructed input. -/
namespace Yulang.I143.C689.PureBranchAdapter
open Yulang.I143.C687
open Yulang.I141.C675 (Resolved Outcome)
open Yulang.I142.C677 (Input Declarative)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)

inductive Atom where
  | variable : Nat → Atom
  | unitRequest : Nat → Atom
  deriving DecidableEq

def Atom.body : Atom → Resolved s
  | .variable i => .var i
  | .unitRequest i => .request i (.lit .unit)

def readAtom : (t : Resolved s) → Option {a : Atom // a.body = t}
  | .var i => some ⟨.variable i,rfl⟩
  | .request i (.lit .unit) => some ⟨.unitRequest i,rfl⟩
  | _ => none

def short (o : Nat) (a : Atom) : Resolved s :=
  .handler .all o a.body (.var 0) (.lit .bool)
def long (o : Nat) (a : Atom) : Resolved s :=
  .handler .all o (.branch (.lit .bool) a.body a.body) (.var 0) (.lit .bool)

def checkedShape : (t : Resolved s) → Option {q : Nat × Atom // long q.1 q.2 = t}
  | .handler .all o (.branch (.lit .bool) left right) (.var 0) (.lit .bool) => do
    let a ← readAtom left
    let b ← readAtom right
    if same : a.val = b.val then
      some ⟨(o,a.val),by
        change long o a.val = _
        have pp : (a.val.body,a.val.body) = (left,right) :=
          Prod.ext a.property ((congrArg (fun x => Atom.body (s := s) x) same).trans b.property)
        exact congrArg (fun q : Resolved s × Resolved s =>
          Resolved.handler .all o (.branch (.lit .bool) q.1 q.2) (.var 0) (.lit .bool)) pp⟩
    else none
  | _ => none

def replacement (i : Input s) : Option {j : Input s //
    (∀ out, Declarative i out ↔ Declarative j out) ∧ (i.Admissible ↔ j.Admissible)} := do
  let q ← checkedShape i.body
  let rebuilt := StripModels.strip i.declarations i.context q.val.1 (q.val.2.body)
  some ⟨rebuilt,⟨fun out => by
    have shape := q.property
    have eq : StripModels.strip2 i.declarations i.context q.val.1 (q.val.2.body) = i := by
      cases i
      simp_all [StripModels.strip2,long]
    rw [← eq]
    exact (StripModels.source_equiv i.declarations i.context q.val.1 _ out).symm,
    Iff.rfl⟩⟩

def normalize (i : Input s) : Input s :=
  match replacement i with
  | some j => j.val
  | none => i

def run (i : Input s) : Outcome s := C678.resume (normalize i)

theorem preserved (i : Input s) :
    (∀ c, Declarative i c ↔ Declarative (normalize i) c) ∧ (i.Admissible ↔ (normalize i).Admissible) := by
  cases found : replacement i with
  | none => simp [normalize,found]
  | some r => simpa only [normalize,found] using r.property

theorem pending_exact (i : Input s) (f : C681.EnvelopeResume.F s)
    (h : run i = .deferred f) (c : Computation) :
    f.Holds (extend Empty.elim c) ↔ Declarative i c :=
  (C678.resumedDeferred_exact (normalize i) f h c).trans ((preserved i).1 c).symm

theorem actual_sound (i : Input s) (ad : i.Admissible)
    (a : Yulang.I141.C675.Alternative s) (member : a ∈ (run i).alternatives)
    (r : a.RParameters) (v : a.VParameters) :
    Declarative i (a.instantiate r v) := by
  have ready := ((preserved i).2).mp ad
  exact ((preserved i).1 _).mpr (C678.resume_sound (normalize i) ready a member r v)

end Yulang.I143.C689.PureBranchAdapter
