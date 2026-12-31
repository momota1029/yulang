import Std

/-!
# Eliminating binary choices by pairwise compatibility

From every pair pick at least one value. Every selected value must be
compatible with itself, and every ordered pair of selected values must be
compatible. No symmetry, reflexivity or equality test on the values is
required. Once the input relation has been evaluated, all work is on the
finite set of occurrence indices.
-/

namespace Yulang.Demand.Binary

variable {α β : Type}

private def Feasible (ok : α → α → Bool) (xs : List (α × α)) : Prop :=
  ∃ ys : List α, (∀ p ∈ xs, p.1 ∈ ys ∨ p.2 ∈ ys) ∧
    ∀ a ∈ ys, ∀ b ∈ ys, ok a b = true

/-- Subsets of a two-element set with pairwise nonempty intersections
have a common element. The diagonal cases include singleton families. -/
private theorem binary_helly (ys : List α) (f g : α → Bool)
    (h : ∀ a ∈ ys, ∀ b ∈ ys, (f a = true ∧ f b = true) ∨ (g a = true ∧ g b = true)) :
    (∀ a ∈ ys, f a = true) ∨ (∀ a ∈ ys, g a = true) := by
  cases e : ys.all f with
  | true => exact .inl (List.all_eq_true.mp e)
  | false =>
    obtain ⟨a, ha, bad⟩ := List.all_eq_false.mp e
    exact .inr fun b hb => ((h a ha b hb).resolve_left (fun hf => bad hf.1)).2

private def supports (ok : α → α → Bool) (x a : α) : Bool :=
  ok x x && ok x a && ok a x

private def mask (ok : α → α → Bool) (p : α × α) (a : α) : Bool × Bool :=
  (supports ok p.1 a, supports ok p.2 a)

private def overlap (u v : Bool × Bool) : Bool := u.1 && v.1 || u.2 && v.2

private def residual (ok : α → α → Bool) (p : α × α) (a b : α) : Bool :=
  ok a b && overlap (mask ok p a) (mask ok p b)

private theorem residual_iff (ok : α → α → Bool) (p : α × α) (a b : α) :
    residual ok p a b = true ↔ ok a b = true ∧
      ((supports ok p.1 a = true ∧ supports ok p.1 b = true) ∨
       (supports ok p.2 a = true ∧ supports ok p.2 b = true)) := by
  simp only [residual, overlap, mask, Bool.and_eq_true, Bool.or_eq_true]

/-- The self check is needed even when there are no remaining requirements.
All later uses of the eliminated pair reduce to a single binary relation. -/
private theorem eliminate (ok : α → α → Bool) (p : α × α) (xs : List (α × α)) :
    Feasible ok (p :: xs) ↔
    (ok p.1 p.1 = true ∨ ok p.2 p.2 = true) ∧ Feasible (residual ok p) xs := by
  constructor
  · rintro ⟨ys, hit, valid⟩
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp hit
    have supported (x : α) (hx : x ∈ ys) (a : α) (ha : a ∈ ys) : supports ok x a = true := by
      simp only [supports, Bool.and_eq_true]
      exact ⟨⟨valid _ hx _ hx, valid _ hx _ ha⟩, valid _ ha _ hx⟩
    refine ⟨head.imp (fun h => valid _ h _ h) (fun h => valid _ h _ h), ys, tail, ?_⟩
    intro a ha b hb
    exact (residual_iff ..).mpr ⟨valid _ ha _ hb,
      head.imp (fun h => ⟨supported _ h _ ha, supported _ h _ hb⟩)
        (fun h => ⟨supported _ h _ ha, supported _ h _ hb⟩)⟩
  · rintro ⟨guard, ys, hit, valid⟩
    have same := binary_helly ys (supports ok p.1) (supports ok p.2)
      (fun a ha b hb => ((residual_iff ..).mp (valid a ha b hb)).2)
    have extend (x : α) (picked : x = p.1 ∨ x = p.2) (self : ok x x = true)
        (all : ∀ a ∈ ys, supports ok x a = true) : Feasible ok (p :: xs) := by
      refine ⟨x :: ys, List.forall_mem_cons.mpr ⟨?_, ?_⟩, ?_⟩
      · rcases picked with rfl | rfl
        · exact .inl List.mem_cons_self
        · exact .inr List.mem_cons_self
      · intro q hq
        exact (hit q hq).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      · simp only [supports, Bool.and_eq_true] at all
        rw [List.forall_mem_cons, List.forall_mem_cons]
        refine ⟨⟨self, fun b hb => (all b hb).1.2⟩, ?_⟩
        intro a ha
        exact List.forall_mem_cons.mpr ⟨(all a ha).2,
          fun b hb => ((residual_iff ..).mp (valid a ha b hb)).1⟩
    cases ys with
    | nil =>
      exact guard.elim (fun h => extend _ (.inl rfl) h (by simp))
        (fun h => extend _ (.inr rfl) h (by simp))
    | cons y ys =>
      have self (x : α) (h : ∀ a ∈ y :: ys, supports ok x a = true) : ok x x = true := by
        simp only [supports, Bool.and_eq_true] at h
        exact (h y List.mem_cons_self).1.1
      exact same.elim (fun h => extend _ (.inl rfl) (self _ h) h)
        (fun h => extend _ (.inr rfl) (self _ h) h)


/-- Lift just the witnesses needed at the finite set of occurrences.
Distinct indices can denote the same element, so no injectivity is needed. -/
private theorem lift_hits (f : α → β) (xs : List (α × α)) (ys : List β)
    (h : ∀ p ∈ xs, f p.1 ∈ ys ∨ f p.2 ∈ ys) :
    ∃ zs : List α, (∀ p ∈ xs, p.1 ∈ zs ∨ p.2 ∈ zs) ∧ ∀ z ∈ zs, f z ∈ ys := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons p xs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp h
    obtain ⟨zs, hit, image⟩ := ih tail
    obtain ⟨z, picked, good⟩ : ∃ z, (p.1 = z ∨ p.2 = z) ∧ f z ∈ ys :=
      head.elim (fun g => ⟨_, .inl rfl, g⟩) (fun g => ⟨_, .inr rfl, g⟩)
    refine ⟨z :: zs, List.forall_mem_cons.mpr ⟨?_, ?_⟩, List.forall_mem_cons.mpr ⟨good, image⟩⟩
    · exact picked.imp (fun eq => List.mem_cons.mpr (.inl eq))
        (fun eq => List.mem_cons.mpr (.inl eq))
    · exact fun q hq => (hit q hq).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

private theorem reindex (ok : β → β → Bool) (f : α → β) (xs : List (α × α)) :
    Feasible (fun i j => ok (f i) (f j)) xs ↔ Feasible ok (xs.map (Prod.map f f)) := by
  constructor
  · rintro ⟨ys, hit, valid⟩
    refine ⟨ys.map f, List.forall_mem_map.mpr ?_, ?_⟩
    · intro p hp
      exact (hit p hp).imp (List.mem_map_of_mem) (List.mem_map_of_mem)
    · rw [List.forall_mem_map]
      exact fun a ha => List.forall_mem_map.mpr (valid a ha)
  · rintro ⟨ys, hit, valid⟩
    obtain ⟨zs, hzs, image⟩ := lift_hits f xs ys (List.forall_mem_map.mp hit)
    exact ⟨zs, hzs, fun a ha b hb => valid _ (image a ha) _ (image b hb)⟩

private abbrev Slot (n : Nat) := Fin (2 * n)
private abbrev Matrix (n : Nat) := Vector (Vector Bool (2 * n)) (2 * n)

variable {n : Nat}

private def slots (n : Nat) : List (Slot n × Slot n) :=
  List.ofFn fun i : Fin n =>
    (⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩)

private def first (n : Nat) : Slot (n + 1) × Slot (n + 1) :=
  (⟨0, by omega⟩, ⟨1, by omega⟩)

private def shift (i : Slot n) : Slot (n + 1) := ⟨i.val + 2, by omega⟩

private theorem slots_succ (n : Nat) :
    slots (n + 1) = first n :: (slots n).map (Prod.map shift shift) := by
  rw [slots, List.ofFn_succ, slots, List.map_ofFn]
  rfl

private def getValue (vs : Vector (α × α) n) (i : Slot n) : α :=
  let p := vs[i.val / 2]'(by omega)
  if i.val % 2 = 0 then p.1 else p.2

private def pack (xs : List (α × α)) : Vector (α × α) xs.length :=
  ⟨xs.toArray, List.size_toArray⟩

private theorem unpack (xs : List (α × α)) :
    (slots xs.length).map (Prod.map (getValue (pack xs)) (getValue (pack xs))) = xs := by
  rw [slots, List.map_ofFn]
  refine Eq.trans ?_ List.ofFn_getElem
  congr 1
  funext i
  simp [Prod.map, getValue, pack, Nat.mul_add_div]


private def tabulate (f : Slot n → Slot n → Bool) : Matrix n :=
  Vector.ofFn fun i => Vector.ofFn (f i)

private def read (m : Matrix n) (i j : Slot n) : Bool := m[i.val][j.val]

private theorem read_tabulate (f : Slot n → Slot n → Bool) : read (tabulate f) = f := by
  funext i j
  simp [read, tabulate]

/-- Each remaining occurrence gets one two-bit support mask. Reading the
old table and intersecting two stored masks takes constant work per cell.
The next stage receives just the new table, with the first two slots gone. -/
private def shrink (m : Matrix (n + 1)) : Matrix n :=
  let masks : Vector (Bool × Bool) (2 * n) :=
    Vector.ofFn fun i => mask (read m) (first n) (shift i)
  tabulate fun i j =>
    read m (shift i) (shift j) && overlap masks[i.val] masks[j.val]

private theorem read_shrink (m : Matrix (n + 1)) :
    read (shrink m) = fun i j => residual (read m) (first n) (shift i) (shift j) := by
  unfold shrink
  dsimp only
  rw [read_tabulate]
  funext i j
  simp [residual]

private def solve : (n : Nat) → Matrix n → Bool
  | 0, _ => true
  | n + 1, m =>
    let p := first n
    (read m p.1 p.1 || read m p.2 p.2) && solve n (shrink m)

private theorem solve_iff (m : Matrix n) :
    solve n m = true ↔ Feasible (read m) (slots n) := by
  induction n with
  | zero =>
    refine iff_of_true rfl ⟨[], ?_, ?_⟩ <;> simp [slots]
  | succ n ih =>
    simp only [solve, Bool.and_eq_true, Bool.or_eq_true, ih, read_shrink, slots_succ, eliminate]
    exact and_congr_right fun _ => reindex _ shift (slots n)

/-- For n pairs, tabulate the input relation on the 2n occurrences once.
Then shrink the Boolean table by two rows and two columns per stage.
At most 4n² input relation calls, cubic Boolean work and quadratic live
table space, assuming constant-time word indexing. -/
def decidePairs (ok : α → α → Bool) (xs : List (α × α)) : Bool :=
  let value := getValue (pack xs)
  solve xs.length (tabulate fun i j => ok (value i) (value j))

theorem decidePairs_iff (ok : α → α → Bool) (xs : List (α × α)) :
    decidePairs ok xs = true ↔
    ∃ ys : List α, (∀ p ∈ xs, p.1 ∈ ys ∨ p.2 ∈ ys) ∧
      ∀ a ∈ ys, ∀ b ∈ ys, ok a b = true := by
  change decidePairs ok xs = true ↔ Feasible ok xs
  simp only [decidePairs, solve_iff, read_tabulate]
  rw [reindex ok (getValue (pack xs)), unpack]

end Yulang.Demand.Binary

namespace Yulang.Demand.Binary

/-!
## Table construction costs

A step tests one pair including its diagonal entries. Each input cell
evaluates one ordered call of the supplied relation. Each later cell reads
the preceding table and at most two precomputed masks. The counters include
the initial table and stop at the first failed diagonal test. This is an
abstract operation count, independent of how expensive the input relation is.
-/

variable {α : Type} {n : Nat}

structure Survey where
  answer : Bool
  steps : Nat
  inputCells : Nat
  tableCells : Nat
  masks : Nat
  deriving Repr

private def cells (m : Matrix n) : Nat :=
  (m.toList.map fun row => row.toArray.size).sum

private theorem cells_eq (m : Matrix n) : cells m = 4 * n ^ 2 := by
  simp [cells, List.map_const']
  grind

private def shrinkCount (m : Matrix (n + 1)) : Matrix n × Nat :=
  let masks : Vector (Bool × Bool) (2 * n) :=
    Vector.ofFn fun i => mask (read m) (first n) (shift i)
  let next := tabulate (n := n) fun i j =>
    read m (shift i) (shift j) && overlap masks[i.val] masks[j.val]
  (next, masks.toArray.size)

private theorem shrinkCount_eq (m : Matrix (n + 1)) :
    shrinkCount m = (shrink m, 2 * n) := by
  exact Prod.ext rfl (Vector.size_toArray _)

private def inspect : (n : Nat) → Matrix n → Survey
  | 0, m => ⟨true, 0, cells m, cells m, 0⟩
  | n + 1, m =>
    let p := first n
    let initial := cells m
    if read m p.1 p.1 || read m p.2 p.2 then
      let (next, count) := shrinkCount m
      let tail := inspect n next
      ⟨tail.answer, tail.steps + 1, initial, initial + tail.tableCells, count + tail.masks⟩
    else ⟨false, 1, initial, initial, 0⟩

def survey (ok : α → α → Bool) (xs : List (α × α)) : Survey :=
  let value := getValue (pack xs)
  inspect xs.length (tabulate fun i j => ok (value i) (value j))

private theorem inspect_eq (m : Matrix n) : (inspect n m).answer = solve n m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inspect, solve, shrinkCount_eq]
    cases read m (first n).1 (first n).1 || read m (first n).2 (first n).2 <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Bool.false_and, Bool.true_and, ih]

theorem survey_exact (ok : α → α → Bool) (xs : List (α × α)) :
    (survey ok xs).answer = decidePairs ok xs := inspect_eq _

private def fullCells : Nat → Nat
  | 0 => 0
  | n + 1 => 4 * (n + 1) ^ 2 + fullCells n

private theorem fullCells_eq (n : Nat) : 3 * fullCells n = 2 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fullCells, Nat.mul_add, ih]
    grind

private theorem inspect_bound (m : Matrix n) :
    let r := inspect n m
    r.steps ≤ n ∧ r.inputCells = 4 * n ^ 2 ∧
    r.tableCells ≤ fullCells n ∧ r.masks + n ≤ n ^ 2 := by
  induction n with
  | zero => simp [inspect, cells_eq, fullCells]
  | succ n ih =>
    obtain ⟨hs, _, hc, hm⟩ := ih (shrink m)
    simp only [inspect, cells_eq, shrinkCount_eq, fullCells]
    split <;> dsimp only <;> refine ⟨?_, rfl, ?_, ?_⟩ <;> grind

/-- The input relation is needed only on the initial square. The later
tables and masks have cubic and quadratic total sizes respectively. -/
theorem survey_bound (ok : α → α → Bool) (xs : List (α × α)) :
    let n := xs.length
    let r := survey ok xs
    r.steps ≤ n ∧ r.inputCells = 4 * n ^ 2 ∧
    3 * r.tableCells ≤ 2 * n * (n + 1) * (2 * n + 1) ∧ r.masks + n ≤ n ^ 2 := by
  unfold survey
  dsimp only
  rw [← fullCells_eq]
  exact (inspect_bound _).imp_right fun h =>
    h.imp_right fun ⟨hc, hm⟩ => ⟨Nat.mul_le_mul_left 3 hc, hm⟩

private theorem inspect_success (m : Matrix n) (h : (inspect n m).answer = true) :
    let r := inspect n m
    r.steps = n ∧ r.tableCells = fullCells n ∧ r.masks + n = n ^ 2 := by
  induction n with
  | zero => simp [inspect, cells_eq, fullCells]
  | succ n ih =>
    simp only [inspect, cells_eq, shrinkCount_eq, fullCells] at h ⊢
    split at h <;> rename_i test
    · rw [ite_eq_left test]
      obtain ⟨hs, hc, hm⟩ := ih (shrink m) h
      dsimp only
      exact ⟨congrArg Nat.succ hs, congrArg _ hc, by grind⟩
    · contradiction

/-- Every successful run actually fills all of the counted matrices. -/
theorem survey_success (ok : α → α → Bool) (xs : List (α × α))
    (h : decidePairs ok xs = true) :
    let n := xs.length
    let r := survey ok xs
    r.steps = n ∧ 3 * r.tableCells = 2 * n * (n + 1) * (2 * n + 1) ∧
    r.masks + n = n ^ 2 := by
  rw [← survey_exact] at h
  unfold survey at h ⊢
  dsimp only at h ⊢
  obtain ⟨hs, hc, hm⟩ := inspect_success _ h
  exact ⟨hs, by rw [hc, fullCells_eq], hm⟩

/-- A known mutually compatible class gives a linear sufficient test.
The certificate is independent of this particular list of pairs. -/
theorem covered (ok : α → α → Bool) (good : α → Bool) (xs : List (α × α))
    (compatible : ∀ a b, good a = true → good b = true → ok a b = true)
    (hit : xs.all (fun p => good p.1 || good p.2) = true) : decidePairs ok xs = true := by
  rw [decidePairs_iff]
  let choose := fun p : α × α => if good p.1 then p.1 else p.2
  have inside (a : α) (ha : a ∈ xs.map choose) : good a = true := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have h := List.all_eq_true.mp hit p hp
    unfold choose
    split
    · assumption
    · rename_i missing
      simpa [missing] using h
  refine ⟨xs.map choose, ?_, fun a ha b hb => compatible a b (inside a ha) (inside b hb)⟩
  intro p hp
  have h : choose p ∈ xs.map choose := List.mem_map_of_mem hp
  unfold choose at h
  split at h
  · exact .inl h
  · exact .inr h

/-- A certificate of positive oracle answers for a forced selection must
include every ordered pair, even when all of those answers are positive. -/
theorem certificate_lower_bound (xs : List α) (distinct : xs.Nodup)
    (queries : List (α × α))
    (certifies : ∀ ok : α → α → Bool, (∀ p ∈ queries, ok p.1 p.2 = true) →
      decidePairs ok (xs.map fun x => (x, x)) = true) :
    xs.length ^ 2 ≤ queries.length := by
  classical
  let ok := fun a b : α => decide ((a, b) ∈ queries)
  have valid := certifies ok (fun p hp => by simpa [ok] using hp)
  obtain ⟨ys, hit, checked⟩ := (decidePairs_iff ..).mp valid
  have sub : xs ⊆ ys := by
    intro x hx
    have hh := List.forall_mem_map.mp hit x hx
    exact hh.elim id id
  let square := xs.flatMap fun x => xs.map fun y => (x, y)
  have many : square.length = xs.length ^ 2 := by
    simp [square, List.length_flatMap, List.map_const', Nat.pow_two]
  have unique : square.Nodup := by
    refine List.pairwise_flatMap.mpr ⟨?_, distinct.imp ?_⟩
    · intro a _
      exact List.pairwise_map.mpr (distinct.imp fun h eq => h (congrArg Prod.snd eq))
    · intro a b ne p hp q hq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
      exact fun eq => ne (congrArg Prod.fst eq)
  rw [← many]
  apply unique.length_le_of_subset
  intro p hp
  obtain ⟨a, ha, row⟩ := List.mem_flatMap.mp hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp row
  exact of_decide_eq_true (checked a (sub ha) b (sub hb))

end Yulang.Demand.Binary
