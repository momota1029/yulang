import Yulang.I146SharedTailC698
import Yulang.I145CloseCheckedLedgerC697

/-! Structural checked readback shared by ordinary and handler-visible
heads.  A head is permitted by a resolved visibility contract, never by
the type of its result.  Public type constructors are unchanged. -/
namespace Yulang.I146.C698.Shared

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C696.Readback (traversalNames cleanCode)
open Yulang.I145.C697.Emitter.FiniteAdapter (signal name_code_eval)
open Yulang.I145.C697.Surface (Checked)

def permitted (keys : List Nat) : Name α → Bool
  | .visible key => keys.contains key
  | _ => true

structure Readback (α : Type) where
  code : CompTerm (Name α)
  display : Checked
  order : List (Name α)

def checked [DecidableEq α] (keys : List Nat) (code : CompTerm (Name α)) :
    Option (Readback α) := do
  let normalized ← Yulang.I145.C697.Surface.checked code
  let order := traversalNames (cleanCode code)
  if order.all (permitted keys) then
    some ⟨code,normalized,order⟩
  else none

def Readback.Up (r : Readback α) (arity : Nat) (p : α → Computation) (out : Computation) : Prop :=
  Comp.le Common.model (r.display.code.eval Common.model (signal r.order (decode arity p))) out

theorem checked_contract [DecidableEq α] (keys : List Nat) (code : CompTerm (Name α))
    (r : Readback α) (had : checked keys code = some r) :
    r.code = code ∧ (∀ d, Name.visible d ∈ r.order → d ∈ keys) ∧
    ∀ arity p out, r.Up arity p out ↔ Comp.le Common.model (code.eval Common.model (decode arity p)) out := by
  cases got : Yulang.I145.C697.Surface.checked code with
  | none => simp [checked,got] at had
  | some display =>
    by_cases allowed : (traversalNames (cleanCode code)).all (permitted keys) = true
    · have eq : some ⟨code,display,traversalNames (cleanCode code)⟩ = some r := by
        simpa [checked,got,allowed] using had
      obtain rfl := Option.some.inj eq.symm
      refine ⟨rfl,?_ ,?_⟩
      · intro d m
        simpa [permitted] using List.all_eq_true.mp allowed (.visible d) m
      · intro arity p out
        unfold Readback.Up
        rw [name_code_eval code display got]
    · simp [checked,got,allowed] at had

theorem checked_absent_without_permission [DecidableEq α] (keys : List Nat)
    (code : CompTerm (Name α)) (key : Nat)
    (inCode : Name.visible key ∈ traversalNames (cleanCode code)) (denied : key ∉ keys) :
    checked keys code = none := by
  cases cleaned : checked keys code with
  | none => rfl
  | some r =>
    unfold checked at cleaned
    cases got : Yulang.I145.C697.Surface.checked code with
    | none => simp [got] at cleaned
    | some display =>
      have deniedAll : (traversalNames (cleanCode code)).all (permitted keys) ≠ true :=
        fun all => denied (by simpa [permitted] using List.all_eq_true.mp all (.visible key) inCode)
      simp [got,deniedAll] at cleaned

end Yulang.I146.C698.Shared
