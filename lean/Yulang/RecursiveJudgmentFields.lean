import Yulang.FieldInference

/-! Inversion of the field elaborator for the declarative recursive judgment.
The witness supplied by a derivation determines the exact projection path,
layout and code returned by elaboration. -/
namespace Yulang.UnifiedInference.FieldInference

open Directed OperationalTyping

variable {n : Nat} {Key Atom : Type} {Γ : List Layout} {l : Layout}
variable {δ : Decls n Key Atom}

private theorem localAt_complete {i : Nat} (p : Local Γ i l) :
    localAt Γ i = some ⟨l, p⟩ := by
  induction p with
  | here => rfl
  | there _ ih => simp [localAt, ih]

private theorem slot_complete {names : List Nat} {key : Nat} {out : Layout}
    (p : Slot names l key out) : slot key names l = some ⟨out, p⟩ := by
  induction p with
  | last => simp [slot]
  | first => simp [slot]
  | next ne _ ih => simp [slot, ne, ih]

theorem Emits.complete {src : Term n Key Atom} {e : Expr n Key Atom (shapes Γ) l.shape}
    (h : Emits δ Γ src l e) : elaborate δ Γ src = some ⟨l, e, h⟩ := by
  induction h with
  | var p => simp [elaborate, localAt_complete p]
  | head found =>
    rw [elaborate]
    split <;> rename_i got <;> rw [found] at got <;> cases got
    rfl
  | lit => rfl
  | pair _ _ left right | letE _ _ left right | app _ _ left right =>
    simp [elaborate, left, right]
  | record found unique fits _ ih =>
    simp [elaborate, ih]
    split <;> rename_i got <;> rw [found] at got <;> cases got
    simp [unique, fits]
  | field found unique fits p _ ih =>
    simp [elaborate, ih]
    split <;> rename_i got <;> rw [found] at got <;> cases got
    simp [unique, fits, slot_complete p]
  | lam _ ih | request _ ih | boundary _ ih => simp [elaborate, ih]
  | handler _ _ _ act ret op => simp [elaborate, act, ret, op]

theorem Compiles.complete {src : Program n Key Atom} {block : Block n Key Atom (shapes Γ) l.shape}
    (h : Compiles δ Γ src l block) : lower δ Γ src = some ⟨l, block, h⟩ := by
  induction h with
  | last e => simp [lower, e.complete]
  | bind e _ ih => simp [lower, e.complete, ih]

end Yulang.UnifiedInference.FieldInference
