import Std

/-! An index of distinct keys in encounter order. Positions are zero
based; a template may turn a position into any printed label. -/
namespace Yulang.CitationOrder
variable {α : Type} [DecidableEq α]

def add (seen : List α) (key : α) :=
  if key ∈ seen then seen else seen ++ [key]

def collect (keys : List α) := keys.foldl add []

private theorem extends_seen (xs seen : List α) :
    ∃ rest, xs.foldl add seen = seen ++ rest := by
  induction xs generalizing seen with
  | nil => exact ⟨[], by simp⟩
  | cons k xs ih =>
    obtain ⟨rest, h⟩ := ih (add seen k)
    rw [List.foldl_cons, h]
    unfold add
    split
    · exact ⟨rest, rfl⟩
    · exact ⟨[k] ++ rest, by simp⟩

private theorem inventory (xs seen : List α) (hs : seen.Nodup) :
    (xs.foldl add seen).Nodup ∧
      ∀ k, k ∈ xs.foldl add seen ↔ k ∈ seen ∨ k ∈ xs := by
  induction xs generalizing seen with
  | nil => simp [hs]
  | cons k xs ih =>
    have next : (add seen k).Nodup := by
      unfold add
      split
      · exact hs
      · simp [List.nodup_append, hs]
        intro a ha h
        subst a
        contradiction
    obtain ⟨unique, mem⟩ := ih _ next
    refine ⟨unique, fun x => ?_⟩
    rw [List.foldl_cons, mem, List.mem_cons]
    by_cases h : k ∈ seen
    · simp [add, h]
      by_cases e : x = k
      · simp [e, h]
      · simp [e]
    · simp [add, h, or_assoc]

theorem exact (xs : List α) :
    (collect xs).Nodup ∧ ∀ k, k ∈ collect xs ↔ k ∈ xs := by
  simpa [collect] using inventory xs [] (by simp)

private theorem append_position (k : α) (xs ys : List α) :
    (xs ++ ys).idxOf k = if k ∈ xs then xs.idxOf k else ys.idxOf k + xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : k = a
    · simp [h]
    · by_cases m : k ∈ xs <;> simp [List.idxOf_cons, h, Ne.symm h, ih, m, Nat.add_assoc]

/-- Later citations cannot move a key that already occurred. -/
theorem stable (xs ys : List α) (k : α) (h : k ∈ xs) :
    (collect (xs ++ ys)).idxOf k = (collect xs).idxOf k := by
  obtain ⟨rest, he⟩ := extends_seen ys (collect xs)
  rw [show collect (xs ++ ys) = collect xs ++ rest by
    simpa only [collect, List.foldl_append] using he]
  simp [append_position, (exact xs).2 k, h]

/-- Its first occurrence gets the next consecutive position. -/
theorem first (xs ys : List α) (k : α) (h : k ∉ xs) :
    (collect (xs ++ k :: ys)).idxOf k = (collect xs).length := by
  obtain ⟨rest, he⟩ := extends_seen ys (add (collect xs) k)
  rw [show collect (xs ++ k :: ys) = add (collect xs) k ++ rest by
    simpa only [collect, List.foldl_append, List.foldl_cons] using he]
  simp [add, List.append_assoc, append_position, (exact xs).2 k, h]

private theorem lookup (xs : List α) (k : α) (h : k ∈ xs) :
    xs[xs.idxOf k]? = some k := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases e : k = a
    · simp [e]
    · have m := (List.mem_cons.mp h).resolve_left e
      simp [List.idxOf_cons, Ne.symm e, ih m]

/-- A citation at any position links to the key at its original rank,
including after appending any later manuscript fragment. -/
theorem destination (xs ys : List α) (k : α) (h : k ∈ xs) :
    (collect (xs ++ ys))[(collect xs).idxOf k]? = some k := by
  rw [← stable xs ys k h]
  have hit : k ∈ collect (xs ++ ys) := by
    rw [(exact _).2]
    exact List.mem_append_left _ h
  exact lookup _ _ hit

end Yulang.CitationOrder

namespace Yulang.Numbering

/- Counts since a scope boundary. Each family has its own counter;
a template can deliberately give several environments the same family. -/
variable {κ : Type} [DecidableEq κ]

def bump (counts : κ → Nat) (event : κ) : κ → Nat :=
  fun key => if key = event then counts key + 1 else counts key

def step (counts : κ → Nat) (event : Option κ) : κ → Nat :=
  match event with
  | none => fun _ => 0
  | some k => bump counts k

theorem count (events : List κ) (start : κ → Nat) (key : κ) :
    ((events.map some).foldl step start) key = start key + events.count key := by
  induction events generalizing start with
  | nil => simp
  | cons k events ih =>
    simp only [List.map_cons, List.foldl_cons, ih, step, bump, List.count_cons]
    by_cases h : k = key
    · simp [h, Nat.add_assoc, Nat.add_comm 1]
    · simp [h, Ne.symm h]

/-- No event before the last reset contributes to the next local number. -/
theorem next_after_reset (history : List (Option κ)) (events : List κ)
    (start : κ → Nat) (key : κ) :
    (history ++ none :: events.map some).foldl step start key + 1 =
      events.count key + 1 := by
  rw [List.foldl_append, List.foldl_cons, count]
  simp [step]

end Yulang.Numbering
