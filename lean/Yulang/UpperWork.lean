import Yulang.SccLocalWork
import Yulang.UpperMasks

/-!
# Upper propagation on the original port graph

An edge i → j means that j supplies i. A demand flows from i to j.
The reference test asks every reachable use independently. The worklist
stores **indices**, not messages. A pop reads the latest upper bound
once, scans all suppliers in order and queues every changed destination.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper

open Region (Lower)

def Required (g : Graph) (seed : Nat → Cap) (j : Nat) (t : Option Lower.Tag) :=
  ∀ i, i < g.size → Path g i j → Allows (seed i) t

structure State where
  table : Array Cap
  work : List Nat

def State.read (s : State) (i : Nat) : Cap := s.table[i]?.getD none

def initial (g : Graph) (seed : Nat → Cap) : State :=
  ⟨Array.ofFn (n := g.size) (fun i => seed i),
    ((List.range g.size).filter fun i => (seed i).isSome).reverse⟩

def send (u : Cap) (s : State) (i : Nat) : State :=
  let v := meet (s.read i) u
  if v = s.read i then s else ⟨s.table.setIfInBounds i v, i :: s.work⟩

def scan (u : Cap) (s : State) (js : List Nat) := js.foldl (send u) s

def pop (g : Graph) (table : Array Cap) (i : Nat) (xs : List Nat) :=
  scan (table[i]?.getD none) ⟨table,xs⟩ (next g i)

variable {g : Graph} {seed : Nat → Cap} {s : State} {i j : Nat}
    {table : Array Cap} {xs : List Nat} {u : Cap}

theorem initial_read (hi : i < g.size) :
    (initial g seed).read i = seed i := by simp [State.read,initial,hi]

theorem queued : i ∈ (initial g seed).work ↔ i < g.size ∧ (seed i).isSome := by
  simp [initial]

theorem send_size (u : Cap) (s : State) (j : Nat) :
    (send u s j).table.size = s.table.size := by
  unfold send; dsimp only; split <;> simp

private theorem update (hi : i < s.table.size) (t : Option Lower.Tag) :
    Allows ((send u s i).read j) t ↔ Allows (s.read j) t ∧ (j = i → Allows u t) := by
  by_cases eq : j = i
  · subst j
    have get : (send u s i).read i = meet (s.read i) u := by
      unfold send; dsimp only; split
      · exact Eq.symm (by assumption)
      · simp [State.read, hi]
    simp only [get,allows_meet,true_implies]
  · unfold send; dsimp only; split <;> simp [State.read,eq,Ne.symm eq]

private structure Scanned (u : Cap) (s : State) (js : List Nat) (r : State) : Prop where
  size : r.table.size = s.table.size
  pushed : ∀ i ∈ r.work, i ∈ s.work ∨ i ∈ js
  stable : ∀ i ∉ r.work, i ∉ s.work ∧ r.read i = s.read i
  exact : ∀ j t, Allows (r.read j) t ↔ Allows (s.read j) t ∧ (j ∈ js → Allows u t)

private theorem scanned (js : List Nat) (ok : ∀ j ∈ js, j < s.table.size) :
    Scanned u s js (scan u s js) := by
  induction js generalizing s with
  | nil => constructor <;> simp [scan]
  | cons i js ih =>
    have h := ih (s := send u s i) (by
      rw [send_size]
      exact fun _ e => ok _ (.tail _ e))
    refine ⟨h.size.trans (send_size _ _ _),?_,?_,?_⟩
    · intro j mem
      rcases h.pushed j mem with m|m
      · unfold send at m; dsimp only at m; split at m
        · exact .inl m
        rcases List.mem_cons.mp m with eq|tail
        · exact .inr (List.mem_cons.mpr (.inl eq))
        · exact .inl tail
      exact .inr (.tail _ m)
    · intro j absent
      obtain ⟨no,e⟩ := h.stable j absent
      change j ∉ s.work ∧ (scan u (send u s i) js).read j = s.read j
      rw [e]
      unfold send at no ⊢; dsimp only at no ⊢; split at no
      · rename_i eq; simp only [eq,↓reduceIte,no,not_false_eq_true,and_self]
      · rename_i ne
        simp only [List.mem_cons,not_or] at no
        rw [ite_eq_right ne]; simp [State.read,no.2,Ne.symm no.1]
    · intro j t
      change Allows ((scan u (send u s i) js).read j) t ↔ _
      rw [h.exact, update (ok _ List.mem_cons_self),List.mem_cons,or_imp,and_assoc]

/-- A pending vertex has already received its new bound. Only vertices
outside the stack promise that they have sent the current bound along
every edge. A self-loop that changes the representation pushes again. -/
structure Correct (g : Graph) (seed : Nat → Cap) (s : State) : Prop where
  size : s.table.size = g.size
  bounded : ∀ i ∈ s.work, i < g.size
  justified : ∀ i t, Required g seed i t → Allows (s.read i) t
  own : ∀ i, i < g.size → ∀ t, Allows (s.read i) t → Allows (seed i) t
  sent : ∀ i ∉ s.work, ∀ j ∈ next g i, ∀ t, Allows (s.read j) t → Allows (s.read i) t

theorem start (g : Graph) (seed : Nat → Cap) : Correct g seed (initial g seed) := by
  refine ⟨Array.size_ofFn, fun _ e => (queued.mp e).1, ?_, ?_, ?_⟩
  · intro i t h
    by_cases hi : i < g.size
    · rw [initial_read hi]; exact h i hi .start
    simp [State.read,initial,hi,Allows]
  · intro i hi t; rw [initial_read hi]; exact id
  · intro i no j edge t _
    have hi := source_lt edge
    rw [initial_read hi]
    have e : seed i = none := by
      by_cases h : seed i = none
      · exact h
      exact False.elim (no (queued.mpr ⟨hi,Option.isSome_iff_ne_none.mpr h⟩))
    rw [e]; trivial

theorem Correct.advance (ok : Bounded g) (h : Correct g seed ⟨table,i::xs⟩) :
    Correct g seed (pop g table i xs) := by
  have p : Scanned (table[i]?.getD none) ⟨table,xs⟩ (next g i) (pop g table i xs) :=
    scanned _ fun _ e => h.size.symm ▸ ok e
  refine ⟨p.size.trans h.size,?_,?_,?_,?_⟩
  · intro j mem
    rcases p.pushed j mem with a|b
    · exact h.bounded _ (.tail _ a)
    exact ok b
  · intro j t req
    exact (p.exact j t).mpr ⟨h.justified _ _ req, fun edge =>
      h.justified _ _ fun _ bound path => req _ bound (path.step edge)⟩
  · exact fun j b t ha => h.own j b t ((p.exact j t).mp ha).1
  · intro j no k edge t ha
    obtain ⟨absent,same⟩ := p.stable j no
    rw [same]
    by_cases eq : j = i
    · subst j; exact ((p.exact k t).mp ha).2 edge
    exact h.sent j (by simp [eq,show j ∉ xs from absent]) k edge t ((p.exact k t).mp ha).1

theorem Correct.exact (h : Correct g seed s) (done : s.work = [])
    (j : Nat) (t : Option Lower.Tag) :
    Allows (s.read j) t ↔ Required g seed j t := by
  refine ⟨?_,h.justified _ _⟩
  intro allow i hi path
  induction path with
  | start => exact h.own i hi t allow
  | step p e ih => exact ih (h.sent _ (by simp [done]) _ e t allow)

end Yulang.UnifiedInference.SccProjection.Upper
