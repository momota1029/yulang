import Std

/-! Alignment of table rows and decoding of response labels. Column j
of a probability matrix refers to the model's j-th level. The inverse
assumption applies only to labels actually observed in the selected rows. -/
namespace Yulang.Statistics.Labels

variable {ι α β γ : Type}

theorem selectedRoundTrip (rows : List ι) (raw : ι → α) (code : α → β) (label : β → α)
    (h : ∀ i ∈ rows, label (code (raw i)) = raw i) :
    ((rows.map raw).map code).map label = rows.map raw := by
  simp only [List.map_map]
  exact List.map_congr_left h

theorem predicted (rows : List ι) (f : ι → β) (labels : β → α) :
    (rows.map f).map labels = rows.map (fun i => labels (f i)) := by
  rw [List.map_map]
  rfl

theorem pairedColumns (order : List β) (labels : β → α) (values : β → γ) :
    (order.map labels).zip (order.map values) =
      order.map (fun i => (labels i, values i)) := by
  induction order with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem reorder (order ids : List β) (h : order.Perm ids) (labels : β → α) :
    (order.map labels).Perm (ids.map labels) :=
  h.map labels

theorem reorderTotals (order ids : List β) (h : order.Perm ids)
    (counts : β → Nat) : (order.map counts).sum = (ids.map counts).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Yulang.Statistics.Labels
