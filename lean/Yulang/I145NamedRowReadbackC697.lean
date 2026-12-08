import Yulang.I145ValueClampC697
import Yulang.CommonSignedResidual

/-! Declared operation names are rigid. A signed occurrence cannot be
discarded merely because its key looks like a handled operation. Translate
the finite, name-only case and keep a residual whenever subtraction
reaches an arbitrary row. -/
namespace Yulang.I145.C697.Named

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonSignedRows

inductive Slot (α : Type) where
  | parameter : α → Slot α
  | operation : Nat → Slot α
  deriving DecidableEq, Repr

def decode (arity : Nat) (ρ : α → Computation) : Slot α → Computation
  | .parameter p => ρ p
  | .operation d => (.base .unit,(commonAlgebra arity).head d)

def minus (handled : List Nat) : RowTerm (Slot α) → Option (RowTerm (Slot α))
  | .empty => some .empty
  | .var (.parameter _) => none
  | .var (.operation d) =>
    some (if d ∈ handled then .empty else .var (.operation d))
  | .join a b => do return .join (← minus handled a) (← minus handled b)

theorem residual_empty (handled : List Nat) :
    commonResidual handled Common.rowEmpty = Common.rowEmpty := by
  funext p
  exact propext ⟨fun h => h.1,False.elim⟩

theorem residual_join (handled : List Nat) (a b : Common.Row) :
    commonResidual handled (Common.rowJoin a b) =
        Common.rowJoin (commonResidual handled a) (commonResidual handled b) := by
  funext p
  exact propext ⟨fun ⟨h,k⟩ => h.elim (fun x => .inl ⟨x,k⟩) (fun y => .inr ⟨y,k⟩),
    fun h => h.elim (fun ⟨x,k⟩ => ⟨.inl x,k⟩) (fun ⟨y,k⟩ => ⟨.inr y,k⟩)⟩

theorem raw_captures (handled : List Nat) (arity op : Nat) :
    Capturable handled (encodeOccurrence (Directed.raw (n := arity) op)) ↔ op ∈ handled := by
  rw [encode_capturable_iff]
  change (op ∈ handled ∧ ∀ j : Fin arity, (Directed.raw (n := arity) op).weights j = 0) ↔ _
  exact ⟨And.left,fun present => ⟨present,fun _ => rfl⟩⟩

theorem residual_head (handled : List Nat) (arity d : Nat) :
    commonResidual handled ((commonAlgebra arity).head d) =
      if d ∈ handled then Common.rowEmpty else (commonAlgebra arity).head d := by
  change commonResidual handled (embedRow [Directed.raw (n := arity) d]) =
    if d ∈ handled then Common.rowEmpty else embedRow [Directed.raw (n := arity) d]
  by_cases h : d ∈ handled
  · simp only [ite_eq_left h]
    funext p
    apply propext
    constructor
    · rintro ⟨⟨raw,present,eq⟩,bad⟩
      obtain rfl := List.mem_singleton.mp present
      exact bad (eq ▸ (raw_captures handled arity d).mpr h)
    · exact False.elim
  · simp only [ite_eq_right h]
    funext p
    apply propext
    constructor
    · exact And.left
    · rintro ⟨raw,present,eq⟩
      refine ⟨⟨raw,present,eq⟩,fun cap => h ?_⟩
      obtain rfl := List.mem_singleton.mp present
      exact (raw_captures handled arity d).mp (eq.symm ▸ cap)

theorem minus_eval (handled : List Nat) (arity : Nat) (ρ : α → Computation)
    (row out : RowTerm (Slot α)) (ran : minus handled row = some out) :
    out.eval Common.model (decode arity ρ) =
      commonResidual handled (row.eval Common.model (decode arity ρ)) := by
  induction row generalizing out with
  | empty =>
    obtain rfl := Option.some.inj ran.symm
    exact (residual_empty handled).symm
  | var key =>
    cases key with
    | parameter _ => cases ran
    | operation d =>
      simp only [minus] at ran
      obtain rfl := Option.some.inj ran.symm
      change (if d ∈ handled then _ else _ : RowTerm (Slot α)).eval _ _ = _
      rw [show ((RowTerm.var (.operation d)).eval Common.model (decode arity ρ)) =
        (commonAlgebra arity).head d from rfl,residual_head]
      change _ = (if d ∈ handled then Common.rowEmpty else embedRow [Directed.raw (n := arity) d])
      by_cases h : d ∈ handled
      · simp only [ite_eq_left h]; rfl
      · simp only [ite_eq_right h]; rfl
  | join a b ha hb =>
    cases x : minus handled a with
    | none => simp [minus,x] at ran
    | some v =>
      cases y : minus handled b with
      | none => simp [minus,x,y] at ran
      | some t =>
        simp only [minus,x,y,Option.pure_def] at ran
        obtain rfl := Option.some.inj ran.symm
        change Common.rowJoin (v.eval Common.model (decode arity ρ)) (t.eval Common.model (decode arity ρ)) = commonResidual _ (Common.rowJoin _ _)
        rw [ha _ x,hb _ y]
        exact (residual_join handled (a.eval Common.model (decode arity ρ))
          (b.eval Common.model (decode arity ρ))).symm

theorem parameter_not_removed (row : α) (handled : List Nat) :
    minus handled (.var (.parameter row)) = none := rfl

namespace Controls

def test : RowTerm (Slot Bool) := .join (.var (.operation 72)) (.var (.operation 71))
def unresolved : RowTerm (Slot Bool) := .join (.var (.operation 72)) (.var (.parameter true))

#guard ((minus [71] test).map fun t => match t with
  | .join (.var (.operation 72)) .empty => true
  | _ => false) == some true
#guard (minus [71] unresolved).isNone

end Controls
end Yulang.I145.C697.Named
