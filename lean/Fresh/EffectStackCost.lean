import Fresh.EffectStackRun

/-! Charge one descriptor insertion per saved window. The restored
    prefix is installed directly above the caller's suspended work. -/
namespace Fresh.Effect.Branch.Machine.Seg
variable {α : Type}

def attach : Saved α → Saved α → Saved α × Nat
  | [], tail => (tail,0)
  | w :: ws, tail =>
    let (out,cost) := attach ws (w :: tail)
    (out,cost+1)

theorem attach_exact (r s : Saved α) :
    attach r s = (r.reverseAux s,r.length) := by
  induction r generalizing s with
  | nil => rfl
  | cons _ _ ih => simp [attach,ih,List.reverseAux]

theorem resume_cost (d : Deck α) (r : Saved α) :
    let (out,cost) := attach r d.freeze
    ({ old := out } : Deck α) = d.restore r ∧ cost = r.length ∧
    (∀ w ∈ out, w ∈ r ∨ w ∈ d.freeze) := by
  rw [attach_exact]
  refine ⟨rfl,rfl,?_⟩
  simp [List.reverseAux_eq]

theorem fresh_only (d : Deck α) (r : Saved α) (a : α) :
    let after := (d.restore r).push a
    after.fresh = #[a] ∧ after.old = (d.restore r).old ∧
      after.view = a :: ((saved r).reverse ++ d.view) := by
  exact ⟨rfl,rfl,by rw [Deck.push_view,Deck.restore_view]⟩

/-- Capture the next adjacent frame by lowering the start offset of the
    top window. All older windows remain shared. -/
theorem coalesce (a : Array α) {lo mid hi : Nat} (l : lo ≤ mid) (h : mid ≤ hi)
    (r : Saved α) :
    saved (⟨a,lo,hi⟩ :: r) = saved (⟨a,lo,mid⟩ :: ⟨a,mid,hi⟩ :: r) := by
  simp only [saved,List.flatMap_cons,← List.append_assoc,Window.adjacent a l h]

end Fresh.Effect.Branch.Machine.Seg
