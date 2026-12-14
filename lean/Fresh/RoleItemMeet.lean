import Fresh.RoleDemandGraph

/-! §6.3. Reopen a column with one upper bound, including when its
    associated value is absent from the result. A use such as
    `if any xs == 2: ...` still restricts the item of Fold. -/
namespace Fresh.RoleDemand
open Interval.UnionFlow (Sub Env Ty System Models)
variable {α : Type}

def caps (c : Labels) (k : Key) (xs : List Item) :=
  xs.flatMap fun x => if x.key c = k then x.bound.hi else []

def meet (s : Env α) : List Nat → Ty α
  | [] => fun _ => True
  | i :: rest => fun v => s i v ∧ meet s rest v

theorem accepts (s : Env α) (t : Ty α) (xs : List Nat) :
    Sub t (meet s xs) ↔ ∀ i ∈ xs, Sub t (s i) := by
  induction xs with
  | nil => simp [Interval.UnionFlow.Sub,meet]
  | cons x xs ih =>
    rw [List.forall_mem_cons,← ih]
    exact ⟨fun h => ⟨fun v m => (h v m).1,fun v m => (h v m).2⟩,
      fun h v m => ⟨h.1 v m,h.2 v m⟩⟩

theorem associated (s : Env α) (t : Ty α) (c k xs) :
    Sub t (meet s (caps c k xs)) ↔
      ∀ x ∈ xs, x.key c = k → ∀ i ∈ x.bound.hi, Sub t (s i) := by
  rw [accepts,caps,List.forall_mem_flatMap]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  by_cases e : x.key c = k <;> simp [e]

namespace Scope
variable (w : Scope) (ids : List Nat)

/-- Reconstruct one column's upper bound at its representative.
    Lower bounds and column sharing are unchanged. -/
def reopen (s : Env α) :=
  let xs := w.items ids
  let c := w.labels ids
  ∀ x ∈ xs, Sub (s x.bound.center) (meet s (caps c (x.key c) xs)) ∧
    (∀ i ∈ x.bound.lo, Sub (s i) (s x.bound.center)) ∧
    ∀ y ∈ xs, x.key c = y.key c → s x.bound.center = s y.bound.center

theorem reopen_exact (s : Env α) : w.reopen ids s ↔ w.Holds ids s := by
  constructor
  · intro h x m
    obtain ⟨hi,lo,eq⟩ := h x m
    exact ⟨⟨rfl,lo,(associated ..).mp hi x m rfl⟩,
      fun y n e => eq y n ((w.key_iff ids m n).mpr e)⟩
  · intro h x m
    refine ⟨(associated ..).mpr ?_,(h x m).1.2.1,?_⟩
    · intro y n e
      exact (w.common ids h m y n e.symm).2.2
    · exact fun y n e => (h x m).2 y n ((w.key_iff ids m n).mp e)

theorem reopen_graph (g : System α) (s : Env α) :
    Models (w.attach ids g) s ↔ Models g s ∧ w.reopen ids s := by
  rw [reopen_exact,attach_exact]

theorem reopen_order {js} (same : ∀ i, i ∈ ids ↔ i ∈ js) (s : Env α) :
    w.reopen ids s ↔ w.reopen js s := by
  rw [reopen_exact,reopen_exact]
  exact w.congr ids same s

end Scope
end Fresh.RoleDemand
