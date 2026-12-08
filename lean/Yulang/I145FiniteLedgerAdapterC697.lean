import Yulang.I145ExtractedRowReadbackC697

/-! Attach finite row closure to the actual encoder ledger. Numeric
allocation has one explicit cut. A centre, an unknown capture, or a
stray out-of-cut slot is never implicitly generalized into the solved
local row-flow problem. -/
namespace Yulang.I145.C697.Emitter.FiniteAdapter

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Heads (Pending)
open Rows (Test checks)

inductive Rigid (n : Nat) where
  | center : Fin n → Rigid n
  | stray : Nat → Rigid n
  deriving DecidableEq

def classify (cut : Nat) : Name n → Heads.Names (Rigid n) cut
  | .parameter (.center c) => .parameter (.inl (.center c))
  | .parameter (.localSlot j) =>
    if h : j < cut then .parameter (.inr ⟨j,h⟩)
    else .parameter (.inl (.stray j))
  | .operation d => .operation d

def params (cut : Nat) (cap : Rigid n → Computation) (locals : Fin cut → Computation) :
    Atom n → Computation
  | .center r => cap (.center r)
  | .localSlot j => if h : j < cut then locals ⟨j,h⟩ else cap (.stray j)

def semantics (arity cut : Nat) (cap : Rigid n → Computation) (locals : Fin cut → Computation) :
    Name n → Computation :=
  Named.decode arity (params cut cap locals)

theorem classifier_exact (arity cut : Nat) (cap : Rigid n → Computation) (locals : Fin cut → Computation) :
    Named.decode arity (Sum.elim cap locals) ∘ classify cut = semantics arity cut cap locals := by
  funext k
  cases k with
  | operation _ => rfl
  | parameter atom =>
    cases atom with
    | center _ => rfl
    | localSlot i =>
      by_cases fit : i < cut <;> simp [semantics,Named.decode,params,classify,fit]

def lowerTest (cut : Nat) : Need n → Test (Heads.Names (Rigid n) cut)
  | .val a b => .value (a.rename (classify cut)) (b.rename (classify cut))
  | .eff a b => .effect (a.rename (classify cut)) (b.rename (classify cut))

def packet (cut : Nat) (draft : Step n) : Pending (Rigid n) cut :=
  ⟨draft.code.rename (classify cut),draft.needs.map (lowerTest cut)⟩

theorem packet_exact (arity cut : Nat) (cap : Rigid n → Computation) (locals : Fin cut → Computation)
    (draft : Step n) (out : Computation) :
    (packet cut draft).Up (Named.decode arity (Sum.elim cap locals)) out ↔
      AllNeeds (semantics arity cut cap locals) draft.needs ∧
      Comp.le Common.model (draft.code.eval Common.model (semantics arity cut cap locals)) out := by
  simp only [Pending.Up,packet,CompTerm.eval_rename,classifier_exact]
  refine and_congr ?_ Iff.rfl
  simp only [checks,AllNeeds,List.forall_mem_map]
  refine forall_congr' fun g => forall_congr' fun _ => ?_
  cases g <;> simp [lowerTest,Test.Holds,Need.Holds,classifier_exact]

theorem actual_step_closure (arity cut : Nat) (draft : Step n)
    (after : Pending (Rigid n) cut) (ran : Heads.closeRows arity (packet cut draft) = some after)
    (cap : Rigid n → Computation) (out : Computation) :
    (∃ locals : Fin cut → Computation,
      AllNeeds (semantics arity cut cap locals) draft.needs ∧
      Comp.le Common.model (draft.code.eval Common.model (semantics arity cut cap locals)) out) ↔
      ∃ free : Fin cut → Computation, after.Up (Named.decode arity (Sum.elim cap free)) out :=
  (exists_congr (fun old => (packet_exact arity cut cap old draft out).symm)).trans
    (Heads.actual_closeRows_exact arity _ after ran cap out)

structure RawRead (n : Nat) where
  limit : Nat
  before : Step n
  after : Heads.Pending (Rigid n) limit

def run (table : Table n) (ast : Yulang.I141.C675.Resolved s) :
    Option (RawRead n) := do
  let (draft,cut) ← visit table [] ast 0
  let after ← Heads.closeRows s (packet cut draft)
  return ⟨cut,draft,after⟩

theorem actual_visited_ledger (table : Table n) (ast : Yulang.I141.C675.Resolved s)
    (returned : RawRead n) (ran : run table ast = some returned) :
    visit table [] ast 0 = some (returned.before,returned.limit) ∧
    Heads.closeRows s (packet returned.limit returned.before) = some returned.after := by
  unfold run at ran
  cases found : visit table [] ast 0 with
  | none => simp [found] at ran
  | some result =>
    obtain ⟨before,limit⟩ := result
    cases forward : Heads.closeRows s (packet limit before) with
    | none => simp [found,forward] at ran
    | some after =>
      simp only [found] at ran
      change (Heads.closeRows s (packet limit before)).bind (fun x => some (RawRead.mk limit before x)) = some returned at ran
      rw [forward] at ran
      obtain rfl := Option.some.inj ran.symm
      exact ⟨rfl,forward⟩

theorem run_retains_visited_models (table : Table n) (ast : Yulang.I141.C675.Resolved s)
    (returned : RawRead n) (ran : run table ast = some returned)
    (cap : Rigid n → Computation) (out : Computation) :
    (∃ locals : Fin returned.limit → Computation,
      AllNeeds (semantics s returned.limit cap locals) returned.before.needs ∧
      Comp.le Common.model (returned.before.code.eval Common.model
          (semantics s returned.limit cap locals)) out) ↔
      ∃ free : Fin returned.limit → Computation,
        returned.after.Up (Named.decode s (Sum.elim cap free)) out :=
  actual_step_closure s returned.limit returned.before returned.after
    (actual_visited_ledger table ast returned ran).2 cap out

#guard (run Yulang.I144.C690.Controls.send.table Yulang.I144.C690.Controls.send.ast).isSome
#guard (run Yulang.I144.C692.PolyControls.escapingInput.table
  Yulang.I144.C692.PolyControls.escapingInput.ast).isSome
#guard (run Yulang.I144.C693.Structural.RecordGap.raw.table
  Yulang.I144.C693.Structural.RecordGap.raw.ast).isSome

end Yulang.I145.C697.Emitter.FiniteAdapter
