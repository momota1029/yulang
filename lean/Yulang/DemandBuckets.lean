import Yulang.DemandIndependent

/-!
# Indexing bounds by their destination

Lower bounds travel to the slots named by the route. An upper bound
stays at its own slot. The accumulator passes from one write to the
next without retaining earlier versions. No equality test on the
computation type or scan of all pairs of factors is needed.
-/

namespace Yulang.Demand.Buckets

variable {m n : Nat} {C : Type}

private abbrev Index (n m : Nat) (C : Type) :=
  Vector (List (Fin m × C) × List (Fin m × C)) n

private def pushLower (x : Fin m × C) (acc : Index n m C) (j : Fin n) : Index n m C :=
  let (lo, hi) := acc[j.val]
  acc.set j.val (x :: lo, hi)

private def put (route : Fin n → List (Fin n)) (k : Fin m) (acc : Index n m C) :
    Bound (Fin n) C → Index n m C
  | .lo i a => (route i).foldl (pushLower (k, a)) acc
  | .hi j b =>
    let (lo, hi) := acc[j.val]
    acc.set j.val (lo, (k, b) :: hi)

/-- Each lower occurrence makes one write per entry of its route,
including duplicates. Each upper occurrence makes one write. -/
def collect (route : Fin n → List (Fin n)) (ps : Vector (Circuit (Bound (Fin n) C)) m) :
    Vector (List (Fin m × C) × List (Fin m × C)) n :=
  Fin.foldl m (fun acc k => ps[k.val].atoms.foldl (put route k) acc)
    (Vector.replicate n ([], []))

private theorem range_fold {α : Type} (f : α → Fin m → α) (x : α) :
    Fin.foldl m f x = (List.finRange m).foldl f x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldl_succ, List.finRange_succ, List.foldl_cons, List.foldl_map, ih]

private theorem project_fold {α β γ : Type}
    (view : α → List γ) (f : α → β → α) (emit : β → List γ)
    (step : ∀ x b, view (f x b) = emit b ++ view x) (xs : List β) (x : α) :
    view (xs.foldl f x) = xs.reverse.flatMap emit ++ view x := by
  induction xs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, ih, step, List.reverse_cons, List.flatMap_append]
    simp only [List.flatMap_singleton, List.append_assoc]

private def view (lower : Bool) (j : Fin n) (acc : Index n m C) :=
  if lower then acc[j.val].1 else acc[j.val].2

private def emit (route : Fin n → List (Fin n)) (lower : Bool) (j : Fin n) (k : Fin m) :
    Bound (Fin n) C → List (Fin m × C)
  | .lo i a => if lower then List.replicate ((route i).count j) (k, a) else []
  | .hi i b => if lower || i != j then [] else [(k, b)]

private theorem pushLower_fold (ds : List (Fin n)) (j : Fin n) (x : Fin m × C)
    (acc : Index n m C) :
    (ds.foldl (pushLower x) acc)[j.val] =
      (List.replicate (ds.count j) x ++ acc[j.val].1, acc[j.val].2) := by
  induction ds generalizing acc with
  | nil => simp
  | cons i ds ih =>
    rw [List.foldl_cons, ih, List.count_cons]
    by_cases eq : i = j
    · subst i
      simp only [pushLower, Vector.getElem_set, ↓reduceIte, beq_self_eq_true,
        List.replicate_succ', List.append_assoc, List.singleton_append]
    · simp [pushLower, Fin.val_inj, eq]

private theorem view_put (route : Fin n → List (Fin n)) (lower : Bool) (j : Fin n) (k : Fin m)
    (acc : Index n m C) (b : Bound (Fin n) C) :
    view lower j (put route k acc b) = emit route lower j k b ++ view lower j acc := by
  cases b with
  | lo i a => cases lower <;> simp [put, emit, view, pushLower_fold]
  | hi i b =>
    by_cases eq : i = j <;> cases lower <;>
      simp [put, emit, view, Fin.val_inj, eq]

private theorem project (route : Fin n → List (Fin n))
    (ps : Vector (Circuit (Bound (Fin n) C)) m) (lower : Bool) (j : Fin n) :
    view lower j (collect route ps) = (List.finRange m).reverse.flatMap
      (fun k => ps[k.val].atoms.reverse.flatMap (emit route lower j k)) := by
  rw [collect, range_fold, project_fold (view lower j) _
    (fun k => ps[k.val].atoms.reverse.flatMap (emit route lower j k))]
  · simp [view]
  · intro acc k
    exact project_fold _ _ _ (view_put route lower j k) _ _


private theorem mem_view (route : Fin n → List (Fin n))
    (ps : Vector (Circuit (Bound (Fin n) C)) m) (lower : Bool) (j : Fin n) (k : Fin m) (a : C) :
    (k, a) ∈ view lower j (collect route ps) ↔
      ∃ l : Fin m, ∃ b ∈ ps[l.val].atoms, (k, a) ∈ emit route lower j l b := by
  rw [project]
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_finRange, true_and]

theorem lower_iff (route : Fin n → List (Fin n))
    (ps : Vector (Circuit (Bound (Fin n) C)) m) (j : Fin n) (k : Fin m) (a : C) :
    (k, a) ∈ (collect route ps)[j.val].1 ↔
      ∃ i, j ∈ route i ∧ Bound.lo i a ∈ ps[k.val].atoms := by
  refine (mem_view route ps true j k a).trans ?_
  constructor
  · rintro ⟨l, _ | _, hb, mem⟩
    · simp only [emit, ite_true, List.mem_replicate, ← Nat.pos_iff_ne_zero, List.count_pos_iff,
        Prod.mk.injEq] at mem
      obtain ⟨path, rfl, rfl⟩ := mem
      exact ⟨_, path, hb⟩
    · simp [emit] at mem
  · rintro ⟨i, path, hb⟩
    exact ⟨k, _, hb, List.mem_replicate.mpr ⟨Nat.ne_of_gt (List.count_pos_iff.mpr path), rfl⟩⟩

theorem upper_iff (route : Fin n → List (Fin n))
    (ps : Vector (Circuit (Bound (Fin n) C)) m) (j : Fin n) (k : Fin m) (b : C) :
    (k, b) ∈ (collect route ps)[j.val].2 ↔ Bound.hi j b ∈ ps[k.val].atoms := by
  refine (mem_view route ps false j k b).trans ?_
  constructor
  · rintro ⟨l, _ | ⟨i, c⟩, hb, mem⟩
    · simp [emit] at mem
    · by_cases eq : i = j
      · subst i
        simp [emit] at mem
        obtain ⟨rfl, rfl⟩ := mem
        exact hb
      · simp [emit, eq] at mem
  · exact fun hb => ⟨k, _, hb, by simp [emit]⟩

/-- Multiplicity in a given destination includes duplicate route entries. -/
def lowerCopies (route : Fin n → List (Fin n)) (j : Fin n) : Bound (Fin n) C → Nat
  | .lo i _ => (route i).count j
  | .hi _ _ => 0

def upperCopies (j : Fin n) : Bound (Fin n) C → Nat
  | .lo _ _ => 0
  | .hi i _ => if i = j then 1 else 0

theorem lower_length (route : Fin n → List (Fin n))
    (ps : Vector (Circuit (Bound (Fin n) C)) m) (j : Fin n) :
    (collect route ps)[j.val].1.length = ((List.finRange m).map fun k =>
      (ps[k.val].atoms.map (lowerCopies route j)).sum).sum := by
  have len (k : Fin m) (b : Bound (Fin n) C) :
      (emit route true j k b).length = lowerCopies route j b := by
    cases b <;> simp [emit, lowerCopies]
  change (view true j (collect route ps)).length = _
  rw [project]
  simp only [List.length_flatMap, List.map_reverse, List.sum_reverse, len]

theorem upper_length (route : Fin n → List (Fin n))
    (ps : Vector (Circuit (Bound (Fin n) C)) m) (j : Fin n) :
    (collect route ps)[j.val].2.length = ((List.finRange m).map fun k =>
      (ps[k.val].atoms.map (upperCopies j)).sum).sum := by
  have len (k : Fin m) (b : Bound (Fin n) C) :
      (emit route false j k b).length = upperCopies j b := by
    cases b with
    | lo => rfl
    | hi i _ => by_cases eq : i = j <;> simp [emit, upperCopies, eq]
  change (view false j (collect route ps)).length = _
  rw [project]
  simp only [List.length_flatMap, List.map_reverse, List.sum_reverse, len]

end Yulang.Demand.Buckets
