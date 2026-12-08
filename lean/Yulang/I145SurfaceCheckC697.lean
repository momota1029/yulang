import Yulang.I145ReadbackRowsC697
import Yulang.I145StableSlotNamingC696

/-! Syntactic stop gate on existing value/row codes: unresolved internal
field demands, default-extension observers and open width markers never
become a checked result. Exact empty is the existing closed empty record.
This is not a text printer, and passing the gate is not proof of principal
typing. -/
namespace Yulang.I145.C697.Surface

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C696.Readback
  (cleanCode cleanCode_eval numbered numbered_eval recover)

inductive Existing : TyTerm α → Prop
  | var (key : α) : Existing (.var key)
  | base (value : Inference.Base) : Existing (.base value)
  | bottom : Existing .bottom
  | top : Existing .top
  | empty : Existing .exactEmpty
  | union : Existing a → Existing b → Existing (.union a b)
  | inter : Existing a → Existing b → Existing (.inter a b)
  | pair : Existing a → Existing b → Existing (.pair a b)
  | record (tag : Nat) : Existing a → Existing b → Existing (.record tag a b)
  | variant (tag : Nat) : Existing a → Existing (.variant tag a)
  | arrow (i o : RowTerm α) : Existing a → Existing b → Existing (.arrow a i b o)

def checkTy : TyTerm α → Bool
  | .var _ | .base _ | .bottom | .top | .exactEmpty => true
  | .pair a b | .union a b | .inter a b | .record _ a b | .arrow a _ b _ =>
      checkTy a && checkTy b
  | .variant _ a => checkTy a
  | .emptyRecord | .required _ _ | .recordDefault _ _ _ => false

theorem check_exact (ty : TyTerm α) : checkTy ty = true ↔ Existing ty := by
  constructor
  · induction ty <;> simp only [checkTy,Bool.and_eq_true] <;> intro h
    case var => exact .var _
    case base => exact .base _
    case bottom => exact .bottom
    case top => exact .top
    case exactEmpty => exact .empty
    case pair _ _ l r => exact .pair (l h.1) (r h.2)
    case union _ _ l r => exact .union (l h.1) (r h.2)
    case inter _ _ l r => exact .inter (l h.1) (r h.2)
    case record tag _ _ l r => exact .record tag (l h.1) (r h.2)
    case variant tag _ l => exact .variant tag (l h)
    case arrow _ _ _ _ l r => exact .arrow _ _ (l h.1) (r h.2)
    all_goals cases h
  · intro h
    induction h <;> simp_all [checkTy]

structure Checked where
  code : CompTerm Nat
  allowed : Existing code.ty

def checked [BEq α] (code : CompTerm α) : Option Checked :=
  let normal := numbered (cleanCode code)
  if h : checkTy normal.ty = true then some ⟨normal,(check_exact _).mp h⟩ else none

theorem returned_code [BEq α] (code : CompTerm α) (out : Checked)
    (h : checked code = some out) : out.code = numbered (cleanCode code) := by
  simp only [checked] at h
  split at h
  · cases h
    rfl
  · cases h

theorem returned_eval [BEq α] [LawfulBEq α] (code : CompTerm α) (out : Checked)
    (h : checked code = some out) (ρ : α → Computation) :
    out.code.eval Common.model (recover (cleanCode code) ρ) = code.eval Common.model ρ := by
  rw [returned_code code out h,numbered_eval,cleanCode_eval]

theorem absence_keeps_code [BEq α] (code : CompTerm α) :
    checked code = none ↔ checkTy (numbered (cleanCode code)).ty = false := by
  simp only [checked]
  split <;> simp_all

namespace Guards

def good : CompTerm Nat :=
  ⟨.arrow (.var 2) (.var 8) (.record 31 (.var 2) .exactEmpty) (.join (.var 8) (.var 9)),.empty⟩

def internal : CompTerm Nat :=
  ⟨.arrow (.var 2) (.var 8) (.record 31 (.required 31 (.var 2)) .exactEmpty)
    (.join (.var 8) (.var 9)),.empty⟩

#guard (checked good).isSome
#guard (checked internal).isNone

end Guards
end Yulang.I145.C697.Surface
