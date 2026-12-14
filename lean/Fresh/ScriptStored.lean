import Fresh.ScriptStateSource

/-! §4.7. All aliases of one computed handler supply the same input
    variable. Joining their rows before projection preserves exactly
    the residuals of the individual calls, including protected marks.
    An unused arrow can still have effects in its arms. -/
namespace Fresh.Effect.ScriptRows.StateRows

variable {n : Nat} {ι : Type}

def shared (rows : ι → Row n) : Row n := fun x => ∃ i, rows i x

theorem Report.shared_exact (r : Report) (checked : r.check = true) (rows : ι → Row n) :
    r.forced r.result (shared rows) = fun x =>
      r.projected (fun _ => False) x ∨ shared (fun i => r.forced r.result (rows i)) x := by
  funext x
  simp only [r.exact checked,Report.projected,shared,false_and,false_or]
  apply propext
  constructor
  · rintro (⟨⟨i,hi⟩,ok⟩ | localOp)
    · exact .inr ⟨i,.inl ⟨hi,ok⟩⟩
    · exact .inl localOp
  · rintro (localOp | ⟨i,⟨hi,ok⟩ | localOp⟩)
    · exact .inr localOp
    · exact .inl ⟨⟨i,hi⟩,ok⟩
    · exact .inr localOp

theorem Report.shared_least (r : Report) (checked : r.check = true) (rows : ι → Row n)
    (used : ι) (upper : Row n) :
    (∀ x, r.forced r.result (shared rows) x → upper x) ↔
    (∀ i x, r.forced r.result (rows i) x → upper x) := by
  rw [r.shared_exact checked]
  constructor
  · exact fun h i x hx => h x (.inr ⟨i,hx⟩)
  · rintro h x (localOp | ⟨i,hx⟩)
    · apply h used
      rw [r.exact checked]
      exact .inr (localOp.resolve_left fun h => h.1)
    · exact h i x hx

theorem Source.Decl.stored (d : Source.Decl) (r : Report)
    (graph : r.check = true) (arms : d.check r = true)
    (rows : ι → Row n) (i : ι) (s : Nat) (t : Trace n Nat) (h : safe (rows i) t) :
    safe (r.forced r.result (shared rows)) (d.interpret r s t) := by
  apply d.execution r graph arms
  exact Trace.Fits.mono h (fun _ hx => ⟨i,hx⟩) (fun _ => id)

end Fresh.Effect.ScriptRows.StateRows
