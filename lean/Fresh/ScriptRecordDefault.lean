import Fresh.ScriptRecordInference

/-! §4.3. Project an inequality onto the two operands or construct
    the least upper bound. The payload carrier can itself be records. -/
namespace Fresh.Effect.ScriptRows.OpenRecord
variable {κ α : Type} [DecidableEq κ]

/-- At an optional position a supplied field has bound A, and a
    missing field selects the fallback B. A certainly-present key
    has only the first alternative. -/
def DefaultBelow (A B T : Interval.UnionFlow.Ty α) :=
  ∀ present : Bool, Interval.UnionFlow.Sub (if present then A else B) T

theorem split (A B T : Interval.UnionFlow.Ty α) :
    DefaultBelow A B T ↔ Interval.UnionFlow.Sub A T ∧ Interval.UnionFlow.Sub B T := by
  exact ⟨fun h => ⟨h true,h false⟩,fun h present => by cases present; exact h.2; exact h.1⟩

theorem least (A B T : Interval.UnionFlow.Ty α) :
    DefaultBelow A B T ↔ Interval.UnionFlow.Sub (Interval.UnionFlow.join A B) T := by
  rw [split]
  exact ⟨fun h x m => m.elim (h.1 x) (h.2 x),
    fun h => ⟨fun x m => h x (.inl m),fun x m => h x (.inr m)⟩⟩

/-- For a concrete argument, an override can mask an incompatible
    fallback. This is distinct from imposing both bounds on an open r. -/
theorem supplied (A B T : Interval.UnionFlow.Ty α) (present : Bool) :
    Interval.UnionFlow.Sub (if present then A else B) T ↔
      (present = true → Interval.UnionFlow.Sub A T) ∧
      (present = false → Interval.UnionFlow.Sub B T) := by
  cases present <;> simp

variable (e : Form κ) (need : Products.Layout κ) (port : κ → Nat)
    (k : κ) (j fallback : Nat)

/-- Read the constraint directly from all first-field-wins lookups.
    The layout carrying the argument and the one selecting the
    fallback are both witnesses, even in the presence of other demands. -/
theorem default_exact (ok : check e need (.unknown port) = true)
    (mem : (k,j) ∈ need) (pick : e.pick k = .optional fallback)
    (s : Interval.UnionFlow.Env α) (T : Interval.UnionFlow.Ty α) :
    (∀ b, Allowed e need (.unknown port) b → ∀ i,
      Products.field k (e.layout b) = some i → Interval.UnionFlow.Sub (s i) T) ↔
    Interval.UnionFlow.Sub (s (port k)) T ∧ Interval.UnionFlow.Sub (s fallback) T := by
  have valid := (feasible e need (.unknown port)).mp ok
  have hit (full : Bool) :
      Products.field k (e.layout (sample e need port full)) =
        some (if full then port k else fallback) := by
    rw [← Form.lookup,sample_lookup e need port full k j mem,pick]
    cases full <;> rfl
  constructor
  · intro h
    exact ⟨h _ (samples e need port valid true) _ (hit true),
      h _ (samples e need port valid false) _ (hit false)⟩
  · intro h b a i lookup
    rw [← Form.lookup,pick] at lookup
    cases found : Products.field k b with
    | none =>
      rw [found] at lookup
      cases lookup
      exact h.2
    | some v =>
      rw [found] at lookup
      cases lookup
      rw [a.2 k _ found]
      exact h.1

/-- A nested field test is an upper bound on the child. In particular
    its subfields are required only if the result asks for them. -/
def Requires (name : κ) (V : α → Prop) (r : κ → Option α) :=
  ∃ v, r name = some v ∧ V v

theorem nested (ok : check e need (.unknown port) = true)
    (mem : (k,j) ∈ need) (pick : e.pick k = .optional fallback)
    (s : Interval.UnionFlow.Env (κ → Option α)) (name : κ) (V : α → Prop) :
    (∀ b, Allowed e need (.unknown port) b → ∀ i,
      Products.field k (e.layout b) = some i → ∀ r, s i r → Requires name V r) ↔
    (∀ r, s (port k) r → Requires name V r) ∧
    (∀ r, s fallback r → Requires name V r) :=
  default_exact e need port k j fallback ok mem pick s (Requires name V)

end Fresh.Effect.ScriptRows.OpenRecord
