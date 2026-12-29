import Fresh.ScriptReinstall

/-! Only visible sites are supplied. Ignoring hidden sites is an input
    condition, as in Fresh.ScriptReinstall. A query cannot introduce
    sites by subsequently filtering out suspended occurrences. -/
namespace NoIntercept

open Fresh Fresh.Components

def sites (visible : List (Nat × Nat)) (op : Nat) :=
  (visible.filter fun q => q.2 == op).map Prod.fst

theorem no_starts (visible : List (Nat × Nat)) (handled : Nat → Bool)
    (miss : ∀ q ∈ visible, handled q.2 = false) {op : Nat} (asked : handled op = true)
    {i : Nat} : i ∉ sites visible op := by
  intro h
  obtain ⟨q, m, _⟩ := List.mem_map.mp h
  obtain ⟨mem, eq⟩ := List.mem_filter.mp m
  have e : q.2 = op := by simpa using eq
  have h' := miss q mem
  rw [e, asked] at h'
  contradiction

theorem no_residual (g : Graph) (visible requests : List (Nat × Nat)) (handled : Nat → Bool)
    (miss : ∀ q ∈ visible, handled q.2 = false) {op : Nat} (asked : handled op = true)
    (starts : List Nat) (subset : ∀ i ∈ starts, i ∈ sites visible op)
    (later : Nat) : later ∉ ScriptSuffix.row g starts requests := by
  intro h
  obtain ⟨q, _, ⟨i, mem, _⟩, _⟩ := (ScriptSuffix.residual ..).mp h
  exact no_starts visible handled miss asked (subset i mem)

#print axioms no_residual
#print axioms Fresh.ScriptReinstall.forward

end NoIntercept
