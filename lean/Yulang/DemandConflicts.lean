import Yulang.DemandLabels
import Yulang.DemandBuckets

/-!
# Finest partition justified by the atoms of the conjuncts

A lower bound meets just the upper bounds at its destination. Each
conflict joins two factors, never two type variables. The comparison
can be skipped if the factors already belong to the same component.
No matrix of factors or list of conflict edges is allocated.
-/

namespace Yulang.Demand.Conflicts

open Labels SignedStructural
open Inference (Comp)

variable {m n : Nat}

private def Refines (s : State m) (f : Fin m → Fin m) :=
  ∀ i j, color s i = color s j → f i = f j

private theorem scan {α : Type} (step : State m → α → State m) (f : Fin m → Fin m)
    (P : α → Prop) (spec : ∀ s x, Refines (step s x) f ↔ Refines s f ∧ P x)
    (xs : List α) (s : State m) :
    Refines (xs.foldl step s) f ↔ Refines s f ∧ ∀ x ∈ xs, P x := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, spec, List.forall_mem_cons, and_assoc]

variable {d : Nat} {K : Type} [DecidableEq K]
local notation "C" => Comp (model d K)
local notation "B" => Bound (Fin n) C
local notation "Entry" => Fin m × C

private def check (x : Entry) (s : State m) (y : Entry) : State m :=
  if color s x.1 = color s y.1 || checkComp x.2 y.2 then s else link s x.1 y.1

private def inspect (s : State m) (row : List Entry × List Entry) :=
  row.1.foldl (fun t x => row.2.foldl (check x) t) s

def labels (route : Fin n → List (Fin n)) (ps : Vector (Circuit B) m) :=
  let rows := Buckets.collect route ps
  let final := (List.finRange n).foldl (fun t j => inspect t rows[j.val]) (start m)
  color final

private def Obligation (f : Fin m → Fin m) (x y : Entry) :=
  f x.1 ≠ f y.1 → checkComp x.2 y.2 = true

private theorem check_spec (f : Fin m → Fin m) (x : Entry) (s : State m) (y : Entry) :
    Refines (check x s y) f ↔ Refines s f ∧ Obligation f x y := by
  unfold check Obligation
  split
  · rename_i same
    refine ⟨fun h => ⟨h, fun ne => ?_⟩, And.left⟩
    exact (Bool.or_eq_true_iff.mp same).resolve_left fun eq => ne (h _ _ (of_decide_eq_true eq))
  · rename_i diff
    constructor
    · intro h
      exact ⟨fun i j eq => h i j (link_keep _ _ _ _ _ eq),
        fun ne => (ne (h _ _ (link_eq ..))).elim⟩
    · rintro ⟨h, ok⟩
      exact link_refines s _ _ f h (Classical.byContradiction fun ne =>
        diff (Bool.or_eq_true_iff.mpr (.inr (ok ne))))

private theorem inspect_spec (f : Fin m → Fin m) (s : State m) (row : List Entry × List Entry) :
    Refines (inspect s row) f ↔
      Refines s f ∧ ∀ x ∈ row.1, ∀ y ∈ row.2, Obligation f x y :=
  scan _ _ _ (fun t x => scan (check x) f _ (check_spec f x) row.2 t) row.1 s

def Safe (g : Flow (Fin n)) (ps : Vector (Circuit B) m) (f : Fin m → Fin m) :=
  ∀ i j, f i ≠ f j → Circuit.Apart g ps[i.val] ps[j.val]

def Routes (g : Flow (Fin n)) (route : Fin n → List (Fin n)) :=
  ∀ i j, j ∈ route i ↔ g.reach i j = true

variable {g : Flow (Fin n)} {route : Fin n → List (Fin n)}

private theorem rows_iff (r : Routes g route) (ps : Vector (Circuit B) m) (f : Fin m → Fin m) :
    (∀ j : Fin n, ∀ x ∈ (Buckets.collect route ps)[j.val].1,
      ∀ y ∈ (Buckets.collect route ps)[j.val].2, Obligation f x y) ↔ Safe g ps f := by
  constructor
  · intro ok
    have one (k l : Fin m) (ne : f k ≠ f l) (a : B) (ha : a ∈ ps[k.val].atoms)
        (b : B) (hb : b ∈ ps[l.val].atoms) : Bound.compatible g a b = true := by
      cases a <;> cases b <;> try rfl
      rename_i i u j t
      cases path : g.reach i j with
      | false => simp [Bound.compatible, path]
      | true =>
        have lo := (Buckets.lower_iff route ps j k u).mpr ⟨i, (r i j).mpr path, ha⟩
        have hi := (Buckets.upper_iff route ps j l t).mpr hb
        simpa only [Bound.compatible, path, Bool.not_true, Bool.false_or] using ok j _ lo _ hi ne
    exact fun i j ne a ha b hb => ⟨one i j ne a ha b hb, one j i ne.symm b hb a ha⟩
  · rintro safe j ⟨k, a⟩ lo ⟨l, b⟩ hi ne
    obtain ⟨i, path, ha⟩ := (Buckets.lower_iff ..).mp lo
    have hb := (Buckets.upper_iff ..).mp hi
    have cmp := (safe k l ne _ ha _ hb).1
    simpa only [Bound.compatible, (r i j).mp path, Bool.not_true, Bool.false_or] using cmp

/-- The computed partition refines a coloring precisely when the latter
never separates a conflicting pair. -/
theorem finest (r : Routes g route) (ps : Vector (Circuit B) m) (f : Fin m → Fin m) :
    (∀ i j, labels route ps i = labels route ps j → f i = f j) ↔ Safe g ps f := by
  let rows := Buckets.collect route ps
  have init : Refines (start m) f := by
    intro i j eq
    simp only [start_color] at eq
    rw [eq]
  have full := scan (fun t (j : Fin n) => inspect t rows[j.val]) f _
    (fun t j => inspect_spec f t rows[j.val]) (List.finRange n) (start m)
  rw [and_iff_right init] at full
  simp only [List.mem_finRange, true_implies] at full
  exact full.trans (rows_iff r ps f)

theorem safe (r : Routes g route) (ps : Vector (Circuit B) m) :
    Safe g ps (labels route ps) :=
  (finest r ps _).mp fun _ _ => id

private theorem unchanged {α β : Type} (xs : List α) (step : β → α → β) (s : β)
    (h : ∀ x ∈ xs, step s x = s) : xs.foldl step s = s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.foldl_cons, h.1, ih h.2]

theorem labels_id (r : Routes g route) {ps : Vector (Circuit B) m}
    (ok : Safe g ps id) : labels route ps = id := by
  have valid := (rows_iff r ps id).mpr ok
  unfold labels
  dsimp only
  rw [unchanged]
  · funext i; exact start_color i
  intro j _
  unfold inspect
  apply unchanged
  intro x hx
  apply unchanged
  intro y hy
  unfold check
  rw [ite_eq_left]
  simp only [start_color, Bool.or_eq_true, decide_eq_true_eq]
  by_cases eq : x.1 = y.1
  · exact .inl eq
  · exact .inr (valid j x hx y hy eq)

end Yulang.Demand.Conflicts
