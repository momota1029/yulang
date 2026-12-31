import Yulang.JoinOrder
import Yulang.DirectStageRank

/-! One item per physical list port. The old logical table stores a copy
of the item, the new index stores its owner. We keep an insertion trace
as a specification of traversal order, not as a runtime data structure.
The probe can choose any traversal determined by that trace. -/
namespace Yulang.SingleTable

open UnifiedInference.DirectStages

variable {α β : Type}

structure Original (α : Type) where
  direct : Nat → Option α
  mirror : Nat → Option α
  keys : List Nat

structure Single (α : Type) where
  ports : List (Option α)
  owner : Nat → Option Nat
  keys : List Nat

def Single.get (s : Single α) (i : Nat) := s.ports[i]?.join

structure Agree (key : Nat → Nat) (o : Original α) (s : Single α) : Prop where
  get : ∀ i, s.get i = o.direct i
  owner : ∀ k i, s.owner k = some i ↔ key i = k ∧ (s.get i).isSome
  read : ∀ k, (s.owner k).bind s.get = o.mirror k
  keys : s.keys = o.keys

variable {key : Nat → Nat} {o : Original α} {s : Single α}

theorem empty (key : Nat → Nat) :
    Agree key (α := α) ⟨fun _ => none, fun _ => none, []⟩ ⟨[], fun _ => none, []⟩ := by
  constructor <;> simp [Single.get]

def Single.grow (s : Single α) (n : Nat) : Single α :=
  { s with ports := s.ports ++ List.replicate n none }

private theorem get_grow (n i : Nat) : (s.grow n).get i = s.get i := by
  unfold Single.get Single.grow
  by_cases hi : i < s.ports.length
  · exact congrArg Option.join (List.getElem?_append_left hi)
  · have le := Nat.le_of_not_lt hi
    rw [List.getElem?_append_right le, List.getElem?_eq_none le, List.getElem?_replicate]
    split <;> rfl

/-- A snapshot may grow independently. Its later omitted stages may
shift unallocated keys, as long as they preserve every allocated key. -/
theorem Agree.grow (h : Agree key o s) (n : Nat) {next : Nat → Nat}
    (stable : ∀ i, i < s.ports.length → next i = key i) :
    Agree next o (s.grow n) := by
  have same : (s.grow n).get = s.get := funext (get_grow n)
  refine ⟨by rw [same]; exact h.get, ?_, by rw [same]; exact h.read, h.keys⟩
  intro k i
  rw [same, show (s.grow n).owner = s.owner from rfl, h.owner]
  by_cases hi : i < s.ports.length
  · rw [stable i hi]
  · simp [Single.get, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

theorem logical_injective (xs : List (Nat × β)) : Function.Injective (logical xs) := by
  apply JoinOrder.logical_injective (fun i => (xs.filter fun p => decide (p.1 ≤ i)).length)
  intro i j le
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    split <;> split <;> simp_all <;> omega

theorem Agree.append (prior extra : List (Nat × β)) (n : Nat)
    (h : Agree (logical prior) o s)
    (fresh : ∀ p ∈ extra, s.ports.length ≤ p.1) :
    Agree (logical (prior ++ extra)) o (s.grow n) := by
  apply h.grow
  intro i hi
  have skip : (extra.filter fun p => decide (p.1 ≤ i)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    have := fresh p hp
    simp; omega
  simp [logical, List.filter_append, skip]

private def write (m : Nat → Option β) (i : Nat) (b : β) (j : Nat) :=
  if i = j then some b else m j

def Original.insert (o : Original α) (key : Nat → Nat) (i : Nat) (x : α) : Original α :=
  ⟨write o.direct i x, write o.mirror (key i) x, o.keys ++ [key i]⟩

def Single.insert (s : Single α) (key : Nat → Nat) (i : Nat) (x : α) : Single α :=
  ⟨s.ports.set i (some x), write s.owner (key i) i, s.keys ++ [key i]⟩

private theorem get_insert (i : Nat) (x : α) (hi : i < s.ports.length) (j : Nat) :
    (s.insert key i x).get j = write s.get i x j := by
  simp only [Single.insert, Single.get, List.getElem?_set, hi, ↓reduceIte, write]
  split <;> rfl

theorem Agree.insert (h : Agree key o s) (inj : Function.Injective key)
    (i : Nat) (x : α) (hi : i < s.ports.length) :
    Agree key (o.insert key i x) (s.insert key i x) := by
  constructor
  · intro j
    rw [get_insert i x hi]
    simp [Original.insert, write, h.get]
  · intro k j
    rw [get_insert i x hi]
    change write s.owner (key i) i k = some j ↔ _
    by_cases eq : key i = k
    · subst k
      by_cases same : i = j
      · subst j; simp [write]
      · simp [write, same, inj.eq_iff, Ne.symm same]
    · by_cases same : i = j
      · subst j; simp [write, eq, h.owner]
      · simp [write, same, eq, h.owner]
  · intro k
    change (write s.owner (key i) i k).bind _ = write o.mirror (key i) x k
    by_cases eq : key i = k
    · simp [write, eq, get_insert i x hi]
    · simp only [write, eq, ↓reduceIte]
      rw [← h.read k]
      cases e : s.owner k with
      | none => rfl
      | some j =>
        have ne : i ≠ j := fun eij => eq (eij ▸ ((h.owner k j).mp e).1)
        simp [get_insert i x hi, write, ne]
  · simp [Original.insert, Single.insert, h.keys]

/-- The second table's entry API makes the same hit/miss decision as
the direct slot read, including on a failed lookup. -/
theorem Agree.lookup (h : Agree key o s) (inj : Function.Injective key) (i : Nat) :
    o.mirror (key i) = s.get i := by
  rw [← h.read]
  cases found : s.owner (key i) with
  | none =>
    cases e : s.get i with
    | none => rfl
    | some x =>
      have live := (h.owner (key i) i).mpr ⟨rfl, by simp [e]⟩
      rw [found] at live
      contradiction
  | some j =>
    rw [inj ((h.owner (key i) j).mp found).1]
    rfl

/-- Replacing an item leaves the index mapping unchanged. Keep the
logical insertion in the layout trace even when the owner is known. -/
theorem Agree.replace (h : Agree key o s) (inj : Function.Injective key)
    (i : Nat) (old x : α) (hit : s.get i = some old) :
    Agree key (o.insert key i x)
      { s with ports := s.ports.set i (some x), keys := s.keys ++ [key i] } := by
  have hi : i < s.ports.length := by
    apply Nat.lt_of_not_ge
    intro miss
    simp [Single.get, List.getElem?_eq_none miss] at hit
  have found := (h.owner (key i) i).mpr ⟨rfl, by simp [hit]⟩
  have same : write s.owner (key i) i = s.owner := by
    funext k
    by_cases eq : key i = k
    · subst k; simp [write, found]
    · simp [write, eq]
  have ok := h.insert inj i x hi
  unfold Single.insert at ok
  rw [same] at ok
  exact ok

def Original.orInsert (o : Original α) (key : Nat → Nat) (i : Nat) (x : α) :
    α × Original α :=
  match o.direct i with
  | some y => (y, { o with keys := o.keys ++ [key i] })
  | none => (x, o.insert key i x)

def Single.orInsert (s : Single α) (key : Nat → Nat) (i : Nat) (x : α) :
    α × Single α :=
  match s.get i with
  | some y => (y, { s with keys := s.keys ++ [key i] })
  | none => (x, s.insert key i x)

/-- Retain the entry operation even on a hit. The layout may depend
on such probes, for example through a capacity check. -/
theorem Agree.orInsert (h : Agree key o s) (inj : Function.Injective key)
    (i : Nat) (x : α) (hi : i < s.ports.length) :
    (s.orInsert key i x).1 = (o.orInsert key i x).1 ∧
    Agree key (o.orInsert key i x).2 (s.orInsert key i x).2 := by
  unfold Single.orInsert Original.orInsert
  rw [h.get]
  cases o.direct i with
  | some =>
    refine ⟨rfl, h.get, h.owner, h.read, ?_⟩
    exact congrArg (· ++ [key i]) h.keys
  | none => exact ⟨rfl, h.insert inj i x hi⟩

def Original.update (o : Original α) (root : α → α) : Original α :=
  ⟨fun i => (o.direct i).map root, fun k => (o.mirror k).map root, o.keys⟩

def Single.update (s : Single α) (root : α → α) : Single α :=
  { s with ports := s.ports.map (Option.map root) }

private theorem get_update (root : α → α) (i : Nat) :
    (s.update root).get i = (s.get i).map root := by
  simp only [Single.update, Single.get, List.getElem?_map]
  cases s.ports[i]? <;> rfl

/-- Two owners may already have the same item. Representatives may
also identify previously different items. No inverse on items is used. -/
theorem Agree.update (h : Agree key o s) (root : α → α) :
    Agree key (o.update root) (s.update root) := by
  constructor
  · intro i; rw [get_update, h.get]; rfl
  · intro k i; rw [get_update]
    change s.owner k = some i ↔ _
    rw [h.owner]
    simp
  · intro k
    change (s.owner k).bind _ = (o.mirror k).map root
    rw [← h.read k]
    cases s.owner k with
    | none => rfl
    | some i => exact get_update root i
  · exact h.keys

abbrev Walk := List Nat → List Nat

/-- A set of joins is the special case with a unit payload. Reading
its owners performs the same walk as decoding each old key by rank.
This holds also for early termination and repeated visits. -/
theorem Agree.decoded (xs : List (Entry β))
    (h : Agree (logical (holes 0 xs)) o s)
    (size : s.ports.length = (keep xs).length)
    (walk : Walk) (live : ∀ k ∈ walk o.keys, (s.owner k).isSome) :
    (walk s.keys).filterMap s.owner = (walk o.keys).map (physical (holes 0 xs)) := by
  rw [h.keys]
  generalize walk o.keys = ks at *
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    obtain ⟨i, found⟩ := Option.isSome_iff_exists.mp (live k (by simp))
    obtain ⟨eq, item⟩ := (h.owner k i).mp found
    have hi : i < s.ports.length := by
      apply Nat.lt_of_not_ge
      intro miss
      simp [Single.get, List.getElem?_eq_none miss] at item
    rw [List.filterMap_cons, found, List.map_cons, ← eq, physical_logical xs i
      (by omega), ih (by intro j hj; exact live j (by simp [hj]))]

def Original.values (o : Original α) (walk : Walk) : List α :=
  (walk o.keys).filterMap o.mirror

def Single.values (s : Single α) (walk : Walk) : List α :=
  (walk s.keys).filterMap fun k => (s.owner k).bind s.get

theorem Agree.values (h : Agree key o s) (walk : Walk) :
    s.values walk = o.values walk := by
  simp [Original.values, Single.values, h.keys, h.read]

/-- Side effects of the representative pass see the old items in order.
The accumulator may track pending rows and declarations. -/
theorem Agree.centers (h : Agree key o s) (walk : Walk) (root : α → α)
    (step : β → α → α → β) (start : β) :
    (s.values walk).foldl (fun b x => step b x (root x)) start =
      (o.values walk).foldl (fun b x => step b x (root x)) start ∧
    Agree key (o.update root) (s.update root) := by
  rw [h.values walk]
  exact ⟨rfl, h.update root⟩

/-- In-place implementation of the simultaneous update. The order is
over physical owners obtained from the logical-key walk. -/
def sweep (root : α → α) (is : List Nat) (ps : List (Option α)) : List α × List (Option α) :=
  match is with
  | [] => ([], ps)
  | i :: rest =>
    let (xs, out) := sweep root rest (ps.modify i (Option.map root))
    ((ps[i]?.join).toList ++ xs, out)

private theorem sweep_spec (root : α → α) (is : List Nat) (uniq : is.Nodup)
    (ps : List (Option α)) :
    (sweep root is ps).1 = is.filterMap (fun i => ps[i]?.join) ∧
    ∀ i, (sweep root is ps).2[i]? =
      if i ∈ is then ps[i]?.map (Option.map root) else ps[i]? := by
  induction is generalizing ps with
  | nil => simp [sweep]
  | cons i is ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp uniq
    obtain ⟨visits, writes⟩ := ih nd (ps.modify i (Option.map root))
    constructor
    · simp only [sweep, visits, List.filterMap_cons]
      have same : (is.filterMap fun j => (ps.modify i (Option.map root))[j]?.join) =
          (is.filterMap fun j => ps[j]?.join) := by
        clear visits writes nd ih uniq
        induction is with
        | nil => rfl
        | cons j js rec =>
          simp only [List.mem_cons, not_or] at fresh
          rw [List.filterMap_cons, List.filterMap_cons,
            List.getElem?_modify_ne _ _ fresh.1, rec fresh.2]
      rw [same]
      cases ps[i]?.join <;> rfl
    · intro j
      simp only [sweep, writes]
      by_cases same : i = j
      · subst j; simp [fresh, List.getElem?_modify_eq]
      · simp [List.getElem?_modify_ne _ _ same, Ne.symm same]

theorem Agree.sweep (h : Agree key o s) (root : α → α) (walk : Walk)
    (once : (walk s.keys).Nodup)
    (allKeys : ∀ k i, s.owner k = some i → k ∈ walk s.keys) :
    sweep root ((walk s.keys).filterMap s.owner) s.ports =
      (o.values walk, (s.update root).ports) := by
  have uniq (ks : List Nat) (nd : ks.Nodup) : (ks.filterMap s.owner).Nodup := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
      rw [List.filterMap_cons]
      cases e : s.owner k with
      | none => exact ih nd
      | some i =>
        refine List.nodup_cons.mpr ⟨?_, ih nd⟩
        intro mem
        obtain ⟨l, hl, el⟩ := List.mem_filterMap.mp mem
        have eq := ((h.owner k i).mp e).1.symm.trans ((h.owner l i).mp el).1
        exact fresh (eq.symm ▸ hl)
  obtain ⟨visits, writes⟩ := sweep_spec root _ (uniq _ once) s.ports
  apply Prod.ext
  · rw [visits, ← h.values, List.filterMap_filterMap]
    rfl
  · apply List.ext_getElem?
    intro i
    rw [writes]
    change _ = (s.ports.map (Option.map root))[i]?
    rw [List.getElem?_map]
    split
    · rfl
    · next absent =>
      have miss : ¬ (s.get i).isSome := by
        intro present
        have found := (h.owner (key i) i).mpr ⟨rfl, present⟩
        exact absent (List.mem_filterMap.mpr ⟨_, allKeys _ _ found, found⟩)
      unfold Single.get at miss
      cases e : s.ports[i]? with
      | none => rfl
      | some x =>
        cases x with
        | none => rfl
        | some => simp [e] at miss

end Yulang.SingleTable
