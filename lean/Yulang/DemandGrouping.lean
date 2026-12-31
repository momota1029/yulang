import Yulang.DemandIndependent

/-!
# Grouping independent conjunctions by color

One pass over the input indices updates an optional accumulator per color.
A second pass emits only occupied colors in index order. A singleton color
returns the original circuit. No identity nodes are added to the output.
-/

namespace Yulang.Demand.Grouping

open Inference (Comp)
open SignedStructural

variable {α : Type} {m : Nat}

private def add (prior : Option (Circuit α)) (p : Circuit α) : Option (Circuit α) :=
  match prior with
  | none => some p
  | some q => some (.both q p)

private def insertAt (ps : Vector (Circuit α) m) (color : Fin m → Fin m)
    (acc : Vector (Option (Circuit α)) m) (i : Fin m) : Vector (Option (Circuit α)) m :=
  let c := (color i).val
  acc.set c (add acc[c] ps[i.val])

private def buckets (ps : Vector (Circuit α) m) (color : Fin m → Fin m) :
    Vector (Option (Circuit α)) m :=
  (List.finRange m).foldl (insertAt ps color) (Vector.replicate m none)

def group (ps : Vector (Circuit α) m) (color : Fin m → Fin m) : List (Circuit α) :=
  let bins := buckets ps color
  (List.finRange m).filterMap (fun i => bins[i.val])

theorem group_length_le (ps : Vector (Circuit α) m) (color : Fin m → Fin m) :
    (group ps color).length ≤ m := by
  simpa only [group, List.length_finRange] using List.length_filterMap_le
    (fun i : Fin m => (buckets ps color)[i.val]) (List.finRange m)

private theorem get_insertAt (ps : Vector (Circuit α) m) (color : Fin m → Fin m)
    (acc : Vector (Option (Circuit α)) m) (i c : Fin m) :
    (insertAt ps color acc i)[c.val] =
      if color i = c then add acc[c.val] ps[i.val] else acc[c.val] := by
  unfold insertAt
  simp only [Vector.getElem_set, Fin.val_inj]
  split <;> simp_all

private theorem fold_spec (ps : Vector (Circuit α) m) (color : Fin m → Fin m)
    (good : Circuit α → Prop) (and : ∀ p q, good (.both p q) ↔ good p ∧ good q)
    (is : List (Fin m)) (c : Fin m) (acc : Vector (Option (Circuit α)) m) :
    (∀ p, (is.foldl (insertAt ps color) acc)[c.val] = some p → good p) ↔
      (∀ p, acc[c.val] = some p → good p) ∧ ∀ i ∈ is, color i = c → good ps[i.val] := by
  induction is generalizing acc with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih, get_insertAt, List.forall_mem_cons, ← and_assoc]
    apply and_congr_left'
    split
    · rename_i h
      cases acc[c.val] <;> simp [add, and, h]
    · rename_i h
      simp [h]

private theorem bucket_spec (ps : Vector (Circuit α) m) (color : Fin m → Fin m)
    (good : Circuit α → Prop) (and : ∀ p q, good (.both p q) ↔ good p ∧ good q)
    (c : Fin m) :
    (∀ p, (buckets ps color)[c.val] = some p → good p) ↔
      ∀ i : Fin m, color i = c → good ps[i.val] := by
  rw [buckets, fold_spec ps color good and]
  simp [List.mem_finRange]

theorem group_forall (ps : Vector (Circuit α) m) (color : Fin m → Fin m)
    (good : Circuit α → Prop) (and : ∀ p q, good (.both p q) ↔ good p ∧ good q) :
    (∀ p ∈ group ps color, good p) ↔ ∀ i : Fin m, good ps[i.val] := by
  unfold group
  dsimp only
  rw [List.forall_mem_filterMap]
  constructor
  · intro h i
    exact (bucket_spec ps color good and (color i)).mp (h _ (List.mem_finRange _)) i rfl
  · intro h c _
    exact (bucket_spec ps color good and c).mpr fun i _ => h i

private theorem id_index (ps : Vector (Circuit α) m) (is : List (Fin m))
    (distinct : is.Nodup) (acc : Vector (Option (Circuit α)) m) (c : Fin m) :
    (is.foldl (insertAt ps id) acc)[c.val] =
      if c ∈ is then add acc[c.val] ps[c.val] else acc[c.val] := by
  induction is generalizing acc with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rw [List.foldl_cons, ih tail, get_insertAt]
    by_cases eq : i = c
    · subst i
      simp [fresh]
    · simp [eq, Ne.symm eq]

theorem group_id (ps : Vector (Circuit α) m) : group ps id = ps.toList := by
  have atIndex : (fun i : Fin m => (buckets ps id)[i.val]) =
      some ∘ (fun i : Fin m => ps[i.val]) := by
    funext i
    simp only [buckets, id_index ps _ (List.nodup_finRange _), List.mem_finRange, ite_true,
      Vector.getElem_replicate, add, Function.comp_apply]
  simp only [group, atIndex, List.filterMap_eq_map]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [List.getElem_map, List.getElem_finRange, Vector.getElem_toList]
    rfl

section Cost

variable (ps : Vector (Circuit α) m) (color : Fin m → Fin m)
  (cost : Circuit α → Nat) (merge : ∀ p q, cost (.both p q) = cost p + cost q)

private def total (is : List (Fin m)) (acc : Vector (Option (Circuit α)) m) : Nat :=
  ((is.filterMap (fun c => acc[c.val])).map cost).sum

private theorem total_cons (i : Fin m) (is : List (Fin m))
    (acc : Vector (Option (Circuit α)) m) :
    total cost (i :: is) acc =
      ((acc[i.val]).map cost).getD 0 + total cost is acc := by
  unfold total
  rw [List.filterMap_cons]
  cases acc[i.val] <;> simp

include merge in
private theorem total_insert (is : List (Fin m)) (distinct : is.Nodup)
    (acc : Vector (Option (Circuit α)) m) (i : Fin m) :
    total cost is (insertAt ps color acc i) = total cost is acc +
      if color i ∈ is then cost ps[i.val] else 0 := by
  induction is with
  | nil => simp [total]
  | cons c is ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rw [total_cons, total_cons cost c is acc, ih tail, get_insertAt]
    by_cases same : color i = c
    · cases acc[c.val] <;> simp [same, fresh, add, merge] <;> omega
    · simp [same, Nat.add_assoc]

include merge in
private theorem total_fold (is : List (Fin m)) (acc : Vector (Option (Circuit α)) m) :
    total cost (List.finRange m) (is.foldl (insertAt ps color) acc) =
      total cost (List.finRange m) acc + (is.map fun i => cost ps[i.val]).sum := by
  induction is generalizing acc with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih, total_insert ps color cost merge _ (List.nodup_finRange _)]
    simp [List.mem_finRange, Nat.add_assoc]

include merge in
/-- Every additive cost is preserved, even for a non-injective coloring. -/
theorem group_cost :
    ((group ps color).map cost).sum = (ps.toList.map cost).sum := by
  rw [← group_id ps]
  change total cost (List.finRange m)
    ((List.finRange m).foldl (insertAt ps color) (Vector.replicate m none)) =
    total cost (List.finRange m)
      ((List.finRange m).foldl (insertAt ps id) (Vector.replicate m none))
  rw [total_fold ps color cost merge, total_fold ps id cost merge]

theorem group_atomCount :
    ((group ps color).map Circuit.atomCount).sum = (ps.toList.map Circuit.atomCount).sum :=
  group_cost ps color _ (fun _ _ => rfl)

theorem group_nodeCount :
    ((group ps color).map (fun p => p.nodeCount + 1)).sum =
      (ps.toList.map (fun p => p.nodeCount + 1)).sum :=
  group_cost ps color _ (fun p q => by simp only [Circuit.nodeCount]; omega)

end Cost

variable {d : Nat} {K ι : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "B" => Bound ι C

/-- The identity used here belongs only to the proof of simultaneous
feasibility. Grouping never emits the empty conjunction. -/
private def together : List (Circuit α) → Circuit α
  | [] => .yes
  | p :: ps => .both p (together ps)

private theorem together_iff (ps : List (Circuit α)) (R : α → Prop) :
    (together ps).Holds R ↔ ∀ p ∈ ps, p.Holds R := by
  induction ps with
  | nil => simp [together, Circuit.Holds]
  | cons p ps ih => rw [together, Circuit.Holds, ih, List.forall_mem_cons]

variable [DecidableEq K]

private theorem apart_together (g : Flow ι) (p : Circuit B) (qs : List (Circuit B))
    (sep : ∀ q ∈ qs, Circuit.Apart g p q) : Circuit.Apart g p (together qs) := by
  induction qs with
  | nil => simp [together, Circuit.Apart]
  | cons q qs ih =>
    rw [List.forall_mem_cons] at sep
    exact Circuit.apart_both_right.mpr ⟨sep.1, ih sep.2⟩

private theorem feasible_together (g : Flow ι) (ps : List (Circuit B))
    (sep : ps.Pairwise (Circuit.Apart g)) :
    (∀ p ∈ ps, Circuit.Feasible g p) ↔ Circuit.Feasible g (together ps) := by
  induction ps with
  | nil =>
    exact ⟨fun _ => ⟨fun _ => (.bottom, []), fun _ _ _ => ⟨.refl _, row_refl _⟩, trivial⟩,
      fun _ _ h => (by cases h)⟩
  | cons p ps ih =>
    obtain ⟨hd, tl⟩ := List.pairwise_cons.mp sep
    rw [List.forall_mem_cons, ih tl, together, Circuit.independent (apart_together g p ps hd)]

theorem group_apart (g : Flow ι) (ps : Vector (Circuit B) m) (color : Fin m → Fin m)
    (safe : ∀ i j, color i ≠ color j → Circuit.Apart g ps[i.val] ps[j.val]) :
    (group ps color).Pairwise (Circuit.Apart g) := by
  apply List.pairwise_filterMap.mpr
  apply List.Pairwise.imp _ (List.nodup_finRange m)
  intro i j ne p hp q hq
  refine (bucket_spec ps color (fun t => Circuit.Apart g t q)
    (fun _ _ => Circuit.apart_both_left) i).mpr ?_ p hp
  intro x hx
  refine (bucket_spec ps color (Circuit.Apart g ps[x.val])
    (fun _ _ => Circuit.apart_both_right) j).mpr ?_ q hq
  intro y hy
  exact safe x y (fun eq => ne (hx.symm.trans (eq.trans hy)))

theorem group_iff (g : Flow ι) (ps : Vector (Circuit B) m) (color : Fin m → Fin m)
    (safe : ∀ i j, color i ≠ color j → Circuit.Apart g ps[i.val] ps[j.val]) :
    (∀ p ∈ group ps color, Circuit.Feasible g p) ↔
      ∃ v, g.Respects v ∧ ∀ i : Fin m, ps[i.val].Holds (Bound.Holds v) := by
  rw [feasible_together g _ (group_apart g ps color safe), Circuit.Feasible]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [together_iff]
  exact group_forall ps color (Circuit.Holds (Bound.Holds v)) (fun _ _ => Iff.rfl)

end Yulang.Demand.Grouping
