import Fresh.ScriptCenters

/-! The adjacency table in §6.5 stores both directions of a list transfer.
Index zero ends a chain. Appending a link only changes its source's head.
The input graph here is after excluding scalar positions and fresh []. -/
namespace Yulang.PackedCenterEdges
open Fresh.Components (Graph)
open Fresh.Interval.UnionFlow (next remaining)
open Fresh.ScriptCenters

structure Table where
  head : Nat → Nat
  links : Array (Nat × Nat)
  bound : ∀ i, head i ≤ links.size

def empty : Table := ⟨fun _ => 0, #[], by simp⟩

def push (t : Table) (i j : Nat) : Table where
  head k := if i = k then t.links.size + 1 else t.head k
  links := t.links.push (j, t.head i)
  bound k := by
    simp only [Array.size_push]
    split
    · exact Nat.le_refl _
    · exact Nat.le.step (t.bound k)

def walk (a : Array (Nat × Nat)) : Nat → List Nat
  | 0 => []
  | k+1 =>
    match a[k]? with
    | none => []
    | some (j, p) => if p ≤ k then j :: walk a p else []
termination_by k => k

private theorem stable (a : Array (Nat × Nat)) (e : Nat × Nat) (k : Nat)
    (h : k ≤ a.size) : walk (a.push e) k = walk a k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [walk]
    | succ k =>
      have lt : k < a.size := h
      rw [walk, walk, Array.getElem?_push_lt lt, Array.getElem?_eq_getElem lt]
      obtain ⟨j,p⟩ := a[k]
      by_cases le : p ≤ k
      · simp [le, ih p (by omega) (by omega)]
      · simp [le]

def read (t : Table) (i : Nat) := walk t.links (t.head i)

theorem read_push (t : Table) (i j k : Nat) :
    read (push t i j) k = if i = k then j :: read t k else read t k := by
  unfold read
  by_cases eq : i = k
  · subst k
    simp only [push, ite_true]
    rw [walk, Array.getElem?_push_size]
    simp [t.bound i, stable _ _ _ (t.bound i)]
  · simp [push, eq, stable _ _ _ (t.bound k)]

def build : Graph → Table
  | [] => empty
  | (i,j)::g => push (push (build g) j i) i j

def paired : Graph → Graph
  | [] => []
  | (i,j)::g => (i,j)::(j,i)::paired g

theorem neighbors (g : Graph) (k : Nat) : read (build g) k = next (paired g) k := by
  induction g with
  | nil => simp [build, empty, read, walk, next, paired]
  | cons e g ih =>
    obtain ⟨i,j⟩ := e
    rw [build, read_push, read_push, ih]
    by_cases a : i = k <;> by_cases b : j = k <;> simp [next, paired, a, b]

variable {α : Type} [DecidableEq α]

/-- The budget measures worklist pops. The caller supplies the proved bound. -/
def scan (t : Table) (seen : Pins α) (todo : Pins α) (budget : Nat) : Option (Pins α) :=
  match todo, budget with
  | [], _ => some seen
  | _::_, 0 => none
  | (i,a)::more, b+1 =>
    if i ∈ seen.map Prod.fst then
      if (i,a) ∈ seen then scan t seen more b else none
    else scan t ((i,a)::seen) ((read t i).map (fun j => (j,a)) ++ more) b

private theorem simulate (g : Graph) (seen todo : Pins α) (b : Nat)
    (h : (solve (paired g) seen todo).pops ≤ b) :
    scan (build g) seen todo b = (solve (paired g) seen todo).result := by
  induction b generalizing seen todo with
  | zero =>
    cases todo with
    | nil => simp [scan, solve]
    | cons p more =>
      obtain ⟨i,a⟩ := p
      rw [solve] at h
      split at h <;> try split at h
      all_goals simp [Scan.bump] at h
  | succ b ih =>
    cases todo with
    | nil => simp [scan, solve]
    | cons p more =>
      obtain ⟨i,a⟩ := p
      rw [scan, neighbors, solve]
      rw [solve] at h
      split <;> rename_i m
      · split <;> rename_i old
        · exact ih _ _ (by simpa [m, old, Scan.bump] using h)
        · rfl
      · exact ih _ _ (by simpa [m, Scan.bump, expand] using h)

theorem equivalent (g : Graph) (pins : Pins α) :
    scan (build g) [] pins (pins.length + 2*g.length) = (solve (paired g) [] pins).result := by
  apply simulate
  apply Nat.le_trans (amortized ..)
  have hl : (paired g).length = 2*g.length := by
    induction g with
    | nil => rfl
    | cons p g ih => cases p; simp [paired, ih]; omega
  rw [← hl]
  exact Nat.add_le_add_left (List.length_filter_le ..) _

private theorem pair_mem (g : Graph) (i j : Nat) :
    (i,j) ∈ paired g ↔ (i,j) ∈ g ∨ (j,i) ∈ g := by
  induction g with
  | nil => simp [paired]
  | cons e g ih =>
    obtain ⟨x,y⟩ := e
    simp only [paired, List.mem_cons, ih, Prod.mk.injEq]
    grind

theorem complete (g : Graph) (pins : Pins α) :
    (scan (build g) [] pins (pins.length + 2*g.length)).isSome = true ↔ ∃ r, Fits g pins r := by
  rw [equivalent]
  constructor
  · intro ok
    obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp ok
    have symm : ∀ i j, (i,j) ∈ paired g → (j,i) ∈ paired g := by
      intro i j; rw [pair_mem, pair_mem]; exact Or.symm
    obtain ⟨fits,cl⟩ := sound _ _ _ symm (by simp [Ready]) h
    exact ⟨_, fits, fun i j e => cl i j ((pair_mem ..).mpr (.inl e))⟩
  · rintro ⟨r,fits,cl⟩
    obtain ⟨_,h,_⟩ := least (paired g) [] pins r ⟨fits,fun i j e =>
      ((pair_mem ..).mp e).elim (cl i j) (fun k => (cl j i k).symm)⟩
    simp [h]

end Yulang.PackedCenterEdges
