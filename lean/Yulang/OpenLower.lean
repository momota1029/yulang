import Yulang.OpenCounting
import Yulang.OpenEdge

/-!
# Optimal number of inclusion edges for a single rectangle

Allow an arbitrary number of existential auxiliary values and cycles,
but only unconditional variable-to-variable subtype edges. This lower
bound does not apply to representations with richer instructions.
-/

namespace Yulang.OpenGraph.Flow

open SignedStructural
variable {n m k d : Nat} {K : Type}
local notation "T" => Ty d K

def get (x : Fin n → T) (y : Fin m → T) (a : Fin k → T) : Node n m k → T :=
  Sum.elim x (Sum.elim y a)

def Satisfies (g : List (Edge n m k)) (x : Fin n → T) (y : Fin m → T) (a : Fin k → T) :=
  ∀ u v, (u, v) ∈ g → Subtype (get x y a u) (get x y a v)

def Exact (d : Nat) (K : Type) (g : List (Edge n m k)) :=
  ∀ (x : Fin n → Ty d K) (y : Fin m → Ty d K),
    (∃ a, Satisfies g x y a) ↔ ∀ i j, Subtype (x i) (y j)

/-- Repairing a single invalid matrix entry by lowering its source and
by raising its target gives two models. Switching just the source back
in the former, or just the target in the latter, must break an edge. -/
theorem Exact.covers {g : List (Edge n m k)} (h : Exact d K g) : Covers g := by
  intro i j
  let x : Fin n → T := fun u => if u = i then .top else .bottom
  let y : Fin m → T := fun v => if v = j then .bottom else .top
  let lo : Fin n → T := fun _ => .bottom
  let hi : Fin m → T := fun _ => .top
  obtain ⟨a, left⟩ := (h lo y).mpr (fun _ _ => .bottom _)
  obtain ⟨b, right⟩ := (h x hi).mpr (fun _ _ => .top _)
  have conflict (c) (sat : Satisfies g x y c) : False := by
    have bad := (h x y).mp ⟨c, sat⟩ i j
    simp only [x, y, ↓reduceIte] at bad
    exact StructuralBase.top_not_bottom bad
  have low (u) (ne : u ≠ Sum.inl i) : get x y a u = get lo y a u := by
    rcases u with t | _
    · have diff : t ≠ i := fun e => ne (by rw [e])
      exact ite_eq_right diff
    · rfl
  have high (v) (ne : v ≠ Sum.inr (Sum.inl j)) : get x y b v = get x hi b v := by
    rcases v with _ | (t | _)
    · rfl
    · have diff : t ≠ j := fun e => ne (by rw [e])
      exact ite_eq_right diff
    · rfl
  constructor
  · apply Classical.byContradiction
    intro absent
    apply conflict a
    intro u v mem
    by_cases e : u = .inl i
    · subst u
      rcases v with t | (t | t)
      · exact right _ (.inl t) mem
      · by_cases eq : t = j
        · exact False.elim (absent ⟨_, mem, .inl (by rw [eq])⟩)
        · change Subtype (x i) (y t)
          simp only [y, eq, ↓reduceIte]
          exact .top _
      · exact False.elim (absent ⟨_, mem, .inr ⟨_, rfl⟩⟩)
    · rw [low u e]
      by_cases f : v = .inl i
      · subst v
        change Subtype _ (x i)
        simp only [x, ↓reduceIte]
        exact .top _
      · rw [low v f]
        exact left u v mem
  · apply Classical.byContradiction
    intro absent
    apply conflict b
    intro u v mem
    by_cases e : v = .inr (.inl j)
    · subst v
      rcases u with t | (t | t)
      · by_cases eq : t = i
        · exact False.elim (absent ⟨_, mem, .inl (by rw [eq])⟩)
        · change Subtype (x t) (y j)
          simp only [x, eq, ↓reduceIte]
          exact .bottom _
      · exact left (.inr (.inl t)) _ mem
      · exact False.elim (absent ⟨_, mem, .inr ⟨_, rfl⟩⟩)
    · rw [high v e]
      by_cases f : u = .inr (.inl j)
      · subst u
        change Subtype (y j) _
        simp only [y, ↓reduceIte]
        exact .bottom _
      · rw [high u f]
        exact right u v mem

def star (n m : Nat) : List (Edge n m 1) :=
  let hub : Node n m 1 := .inr (.inr 0)
  (List.finRange n).map (fun i => (.inl i, hub)) ++
  (List.finRange m).map (fun j => (hub, .inr (.inl j)))

theorem star_length (n m : Nat) : (star n m).length = n + m := by simp [star]

theorem star_exact (d : Nat) (K : Type) (n m : Nat) : Exact d K (star n m) := by
  intro x y
  let hub : Node n m 1 := .inr (.inr 0)
  constructor
  · rintro ⟨u, sat⟩ i j
    exact .trans (sat (.inl i) hub (by simp [star, hub]))
      (sat hub (.inr (.inl j)) (by simp [star, hub]))
  · intro cross
    let values := (List.finRange n).map x
    refine ⟨fun _ => ValueBounds.joinTypes values, ?_⟩
    intro u v edge
    rcases List.mem_append.mp edge with edge | edge
    · obtain ⟨i, hi, eq⟩ := List.mem_map.mp edge
      cases eq
      exact ValueBounds.le_joinTypes RowLe values _ (List.mem_map_of_mem hi)
    · obtain ⟨j, _, eq⟩ := List.mem_map.mp edge
      cases eq
      exact (ValueBounds.joinTypes_le_iff RowLe values (y j)).mpr
        (List.forall_mem_map.mpr fun i _ => cross i j)

theorem star_optimal (g : List (Edge n m k)) (h : Exact d K g) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (star n m).length ≤ g.length := by
  rw [star_length]
  exact lower_bound g h.covers hn hm

theorem without_auxiliaries (g : List (Edge n m 0)) (h : Exact d K g) :
    n * m ≤ g.length := original_bound g h.covers

/-- The actual emitter uses the optimal count for two lists of distinct
variables on disjoint sides. Their indices are those of the source problem. -/
def rectangle (n m : Nat) : Job (n + m) :=
  ⟨(List.finRange n).map fun i => .var (Fin.castAdd m i),
   (List.finRange m).map fun j => .var (Fin.natAdd n j)⟩

theorem emitted_length (r : Fin (n + m) → Directed.Row d K) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ((rectangle n m).emit r (0 : Fin 1)).length = n + m := by
  have many (j : Job (n + m)) (l : 2 ≤ j.left.length) (s : 2 ≤ j.right.length) :
      (j.emit r (0 : Fin 1)).length = j.width := by
    cases j with
    | mk xs ys =>
      cases xs with
      | nil => simp at l
      | cons x xs =>
        cases xs with
        | nil => simp at l
        | cons =>
          cases ys with
          | nil => simp at s
          | cons y ys =>
            cases ys with
            | nil => simp at s
            | cons => simp [Job.emit, Job.width]; omega
  rw [many _ (by simpa [rectangle]) (by simpa [rectangle])]
  simp [rectangle, Job.width]

theorem emitted_optimal (r : Fin (n + m) → Directed.Row d K)
    (g : List (Edge n m k)) (h : Exact d K g) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ((rectangle n m).emit r (0 : Fin 1)).length ≤ g.length := by
  rw [emitted_length r hn hm]
  exact lower_bound g h.covers hn hm

end Yulang.OpenGraph.Flow
