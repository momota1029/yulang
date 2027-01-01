/-!
# Recollecting one unpublished declaration after a failed receiver trial

S includes every externally observable scheduler and driver write. G is
the collected local graph together with the continuation's local inputs.
R includes errors and unsupported outcomes. Both paths reach collection.
The counts cover only collections, trials and preservation copies at this
boundary. No assumptions about allocations inside the solver are made.
-/
namespace Yulang.UnifiedInference.CollectionReplay

inductive Outcome (R S : Type) where
  | skip
  | commit (result : R × S)
  | failed (dirty : S)

structure Run (R S : Type) where
  result : R × S
  collections : Nat
  trials : Nat
  copies : Nat

variable {G S R K : Type} (collect : S → G × S) (trial : G × S → Outcome R S)
  (ordinary : G × S → R × S)

/-- A trial on an independent copy leaves the original inputs intact. -/
def copied (s : S) : Run R S :=
  let input := collect s
  match trial input with
  | .skip => ⟨ordinary input, 1, 0, 0⟩
  | .commit result => ⟨result, 1, 1, 1⟩
  | .failed _ => ⟨ordinary input, 1, 1, 1⟩

variable (save : S → K) (restore : K → S → S) (again : S → G × S)

/-- On failure the graph is gone. Recollection enters the ordinary
continuation directly, with speculative selection disabled. -/
def consume (s : S) : Run R S :=
  let checkpoint := save s
  let input := collect s
  match trial input with
  | .skip => ⟨ordinary input, 1, 0, 0⟩
  | .commit result => ⟨result, 1, 1, 0⟩
  | .failed dirty => ⟨ordinary (again (restore checkpoint dirty)), 2, 1, 0⟩

/-- Only a reachable failure needs restoration and reproducibility.
G and S expose exactly the inputs of the ordinary continuation. -/
theorem equivalent (s : S)
    (rollback : ∀ dirty, trial (collect s) = .failed dirty → restore (save s) dirty = s)
    (replay : ∀ dirty, trial (collect s) = .failed dirty →
      again s = collect s) :
    (consume collect trial ordinary save restore again s).result =
      (copied collect trial ordinary s).result := by
  simp only [consume, copied]
  cases h : trial (collect s) with
  | skip | commit => rfl
  | failed dirty =>
    change ordinary (again (restore (save s) dirty)) = ordinary (collect s)
    rw [rollback dirty h, replay dirty h]

/-- Both versions attempt the same number of trials. The only extra
collection occurs on failure, even if that collection would permit a trial. -/
theorem costs (s : S) :
    let old := copied collect trial ordinary s
    let new := consume collect trial ordinary save restore again s
    old.collections = 1 ∧ old.copies = old.trials ∧ new.copies = 0 ∧
    new.trials = old.trials ∧ new.trials ≤ 1 ∧
    (new.trials = 0 ↔ trial (collect s) = .skip) ∧
    1 ≤ new.collections ∧ new.collections ≤ 2 ∧
    (new.collections = 2 ↔ ∃ dirty, trial (collect s) = .failed dirty) := by
  simp only [consume, copied]
  cases trial (collect s) <;> simp

end Yulang.UnifiedInference.CollectionReplay
