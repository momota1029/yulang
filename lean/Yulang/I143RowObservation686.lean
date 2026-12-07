import Yulang.I143C685Preservation

/-! Membership formulas for the two signed arrow-row observations. -/
namespace Yulang.I143.C686.RowObservation
open Common (Row Occurrence rowLe)
open CommonFinite (MaskedProbeStep ProbeAt)
open C681.Rectangles (T)
open C685.ArrowShape (E O probe_eq)

def rowFold (output : Bool) (P : Row → Prop) : T → Prop
  | .bottom => True
  | .union u v => rowFold output P u ∧ rowFold output P v
  | .inter u v => rowFold output P u ∨ rowFold output P v
  | .mask _ u => rowFold output P u
  | .arrow _ ri _ ro => P (if output then ro else ri)
  | _ => False

theorem mono (b : Bool) (P Q : Row → Prop) (D : T)
    (hyp : ∀ R, P R → Q R) : rowFold b P D → rowFold b Q D := by
  induction D <;> simp_all [rowFold]
  case inter x y ihx ihy => exact fun h => h.elim (fun h => Or.inl (ihx h)) (fun h => Or.inr (ihy h))

theorem congr (b : Bool) (P Q : Row → Prop) (D : T) (h : ∀ R, P R ↔ Q R) :
    rowFold b P D ↔ rowFold b Q D :=
  ⟨mono b P Q D fun R => (h R).mp,mono b Q P D fun R => (h R).mpr⟩

private theorem masked_in (D : T) (e : E) (f : T → T → Prop) (m : List Nat) (a : Row) :
    MaskedProbeStep rowLe e f m D (.arrowInputRow a) ↔ rowFold false (rowLe a) D := by
  induction D generalizing m <;> simp_all [MaskedProbeStep,rowFold]

private theorem masked_out (D : T) (e : E) (f : T → T → Prop) (m : List Nat) (a : Row) :
    MaskedProbeStep rowLe e f m D (.arrowOutputRow a) ↔ rowFold true (fun R => rowLe R a) D := by
  induction D generalizing m <;> simp_all [MaskedProbeStep,rowFold]

theorem in_probe (D : T) (e : E) (r : Nat) (a : Row) :
    ProbeAt rowLe r e D (.arrowInputRow a) ↔ rowFold false (rowLe a) D := by
  rw [probe_eq]
  exact masked_in D e _ [] a

theorem out_probe (D : T) (e : E) (r : Nat) (a : Row) :
    ProbeAt rowLe r e D (.arrowOutputRow a) ↔ rowFold true (fun R => rowLe R a) D := by
  rw [probe_eq]
  exact masked_out D e _ [] a

def inAt (D : T) (p : Occurrence) : Prop := rowFold false (fun R => R p) D
def outGap (D : T) (p : Occurrence) : Prop := rowFold true (fun R => ¬ R p) D

def singleton (p : Occurrence) : Row := fun q => q = p
def except (p : Occurrence) : Row := fun q => q ≠ p

theorem in_single (D : T) (p : Occurrence) :
    rowFold false (rowLe (singleton p)) D ↔ inAt D p := by
  apply congr
  intro R
  exact ⟨fun h => h p rfl,fun h q same => same.symm ▸ h⟩

theorem out_single (D : T) (p : Occurrence) :
    rowFold true (fun R => rowLe R (except p)) D ↔ outGap D p := by
  apply congr
  intro R
  exact ⟨fun h yes => h p yes rfl,fun h q yes same => h (same ▸ yes)⟩

theorem in_condition (D : T) (I : Row) :
    (∀ a, rowFold false (rowLe a) D → rowLe a I) ↔ ∀ p, inAt D p → I p := by
  constructor
  · intro h p seen
    exact h (singleton p) ((in_single D p).mpr seen) p rfl
  · intro h a fold p seen
    exact h p (mono false (rowLe a) (fun R => R p) D (fun _ below => below p seen) fold)

theorem out_condition (D : T) (R : Row) :
    (∀ a, rowFold true (fun C => rowLe C a) D → rowLe R a) ↔
      ∀ p, outGap D p → ¬ R p := by
  constructor
  · intro h p gap present
    exact h (except p) ((out_single D p).mpr gap) p present rfl
  · intro h a fold p present
    apply Classical.byContradiction
    intro absent
    have gap : outGap D p :=
      mono true (fun C => rowLe C a) (fun C => ¬ C p) D
        (fun _ below member => absent (below p member)) fold
    exact h p gap present

end Yulang.I143.C686.RowObservation
