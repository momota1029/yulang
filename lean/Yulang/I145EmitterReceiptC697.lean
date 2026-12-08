import Yulang.I145EmitterC697
import Yulang.I144FamilyHandoffProofC695

/-! Attach the preview to the actual family continuation, without replacing
that continuation by a hand-supplied typing/model witness. A candidate is
not the I-145 frozen exterior return; the remaining universal comparison
is not made part of the input or asserted here. -/
namespace Yulang.I145.C697.Emitter

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I144
open C690.Fragment (Program)
open C690.Interface (Valuation Typed)
open Yulang.I143.C689
open Yulang.I145.C696.Readback (cleanCode recover traversalNames)

structure Receipt (n : Nat) where
  result : Surface.Checked
  names : List (Name n)

def namesDecode (names : List (Name n)) (v : Fin n → Common.Ty) (free : Nat → Computation)
    (idx : Nat) : Computation :=
  match names[idx]? with
  | none => (.bottom,Common.rowEmpty)
  | some k => decode v free k

def Receipt.Up (x : Receipt n) (v : Fin n → Common.Ty) (out : Computation) : Prop :=
  ∃ free : Nat → Computation,
    Comp.le Common.model (x.result.code.eval Common.model (namesDecode x.names v free)) out

def read (i : SymbolicEntry.Input n) : Option (Receipt n) := do
  let code ← preview i.table i.ast
  let result ← Surface.checked code
  return ⟨result,traversalNames (cleanCode code)⟩

theorem read_models (i : SymbolicEntry.Input n) (c : Code n)
    (selected : Receipt n) (generated : preview i.table i.ast = some c) (ran : read i = some selected)
    (v : Fin n → Common.Ty) (out : Computation) :
    selected.Up v out ↔
      ∃ free : Nat → Computation, Comp.le Common.model (c.eval Common.model (decode v free)) out := by
  simp only [read,generated] at ran
  cases test : Surface.checked c with
  | none => simp [test] at ran
  | some display =>
    change (Surface.checked c).bind (fun x => some ⟨x,traversalNames (cleanCode c)⟩) = some selected at ran
    rw [test] at ran
    obtain rfl := Option.some.inj ran.symm
    have equal (free : Nat → Computation) :
        namesDecode (traversalNames (cleanCode c)) v free = recover (cleanCode c) (decode v free) := by
      funext k
      unfold namesDecode recover
      cases (traversalNames (cleanCode c))[k]? <;> rfl
    unfold Receipt.Up
    constructor <;> rintro ⟨free,model⟩ <;> refine ⟨free,?_⟩
    · rw [equal,Surface.returned_eval c display test (decode v free)] at model
      exact model
    · rw [equal,Surface.returned_eval c display test (decode v free)]
      exact model

inductive View (i : SymbolicEntry.Input n) where
  | retained (prev : C695.View (Program.family (s := 1) i))
  | candidate (source : C695.Receipt (Program.family (s := 1) i)) (code : Receipt n)

def readActual (i : SymbolicEntry.Input n) : View i :=
  match C695.FamilyHandoff.run (s := 1) i with
  | .resumed r => match read i with
    | some picked => .candidate r picked
    | none => .retained (.resumed r)
  | prev => .retained prev

theorem attach (i : SymbolicEntry.Input n) (r : C695.Receipt (Program.family (s := 1) i))
    (resumed : C695.FamilyHandoff.run i = .resumed r) (c : Receipt n)
    (encoded : read i = some c) : readActual i = .candidate r c := by
  simp [readActual,resumed,encoded]

theorem retained_resume (i : SymbolicEntry.Input n)
    (r : C695.Receipt (Program.family (s := 1) i))
    (resumed : C695.FamilyHandoff.run i = .resumed r) (pending : read i = none) :
    readActual i = .retained (.resumed r) := by
  simp [readActual,resumed,pending]

theorem actual_comparison (i : SymbolicEntry.Input n) (r : C695.Receipt (Program.family (s := 1) i))
    (ran : C695.FamilyHandoff.run i = .resumed r)
    (c : Receipt n) (v : Valuation (Program.family (s := 1) i)) (out : Computation)
    (model : Typed (Program.family (s := 1) i) v out ↔ c.Up v out) :
    C695.FamilyHandoff.start i = .deferred r.before ∧
      (r.before.Holds v out ↔ c.Up v out) ∧ (r.plan.Up v out ↔ c.Up v out) :=
  let h := C695.FamilyHandoff.authentic_models i r ran
  let orig := (C690.Rejection.deferred_models r.before v out).trans model
  ⟨h.1,orig,(h.2 v out).symm.trans orig⟩

end Yulang.I145.C697.Emitter
