import Yulang.AssociatedRows

/-!
# Linear comparison of canonical associated rows

`scan` is one cursor per sorted input. For intersection collect only
matches. For inclusion ignore the matches and stop at the first missing
left key. `work` counts comparisons even if that early exit is omitted.
Fixed row equality is direct list equality. A shared variable needs only
its representative, and an empty cap can be recognized without traversal.
-/

namespace Yulang.UnifiedInference.AssociatedRows

abbrev Sorted (xs : Keys) := xs.Pairwise (· < ·)

structure Scan where
  common : Keys
  covered : Bool
  steps : Nat

private def miss (r : Scan) : Scan := ⟨r.common, false, r.steps + 1⟩
private def advance (r : Scan) : Scan := ⟨r.common, r.covered, r.steps + 1⟩
private def hit (a : Nat) (r : Scan) : Scan := ⟨a :: r.common, r.covered, r.steps + 1⟩

def scan : Keys → Keys → Scan
  | [], _ => ⟨[], true, 0⟩
  | _ :: _, [] => ⟨[], false, 0⟩
  | a :: as, b :: bs =>
    if a < b then
      miss (scan as (b :: bs))
    else if b < a then
      advance (scan (a :: as) bs)
    else
      hit a (scan as bs)
termination_by xs ys => xs.length + ys.length

theorem work (xs ys : Keys) : (scan xs ys).steps ≤ xs.length + ys.length := by
  fun_induction scan xs ys <;> simp_all [miss, advance, hit] <;> omega

theorem sublist (xs ys : Keys) : (scan xs ys).common.Sublist xs := by
  fun_induction scan xs ys <;> simp_all [miss, advance, hit] <;> first
    | apply List.Sublist.cons; assumption
    | apply List.Sublist.cons_cons; assumption

theorem ordered {xs : Keys} (h : Sorted xs) (ys : Keys) : Sorted (scan xs ys).common :=
  h.sublist (sublist xs ys)

private theorem skip {xs : Keys} {a b : Nat} (h : a < b) (ok : Sorted (b :: xs)) :
    a ∉ b :: xs := by
  intro mem
  rcases List.mem_cons.mp mem with eq | tail
  · exact (Nat.ne_of_lt h) eq
  · exact Nat.lt_asymm h ((List.pairwise_cons.mp ok).1 a tail)

theorem meet {xs ys : Keys} (hx : Sorted xs) (hy : Sorted ys) (k : Nat) :
    k ∈ (scan xs ys).common ↔ k ∈ xs ∧ k ∈ ys := by
  fun_induction scan xs ys with
  | case1 => simp
  | case2 => simp
  | case3 a as b bs lt ih =>
    simp only [miss, ih (List.pairwise_cons.mp hx).2 hy]
    exact ⟨fun h => ⟨.tail _ h.1, h.2⟩, fun h =>
      ⟨(List.mem_cons.mp h.1).resolve_left fun e => skip lt hy (e ▸ h.2), h.2⟩⟩
  | case4 a as b bs ge lt ih =>
    simp only [advance, ih hx (List.pairwise_cons.mp hy).2]
    exact ⟨fun h => ⟨h.1, .tail _ h.2⟩, fun h =>
      ⟨h.1, (List.mem_cons.mp h.2).resolve_left fun e => skip lt hx (e ▸ h.1)⟩⟩
  | case5 a as b bs ge le ih =>
    have eq : b = a := by omega
    subst b
    simp only [hit, List.mem_cons, ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2, or_and_left]

theorem coverage {xs ys : Keys} (hx : Sorted xs) (hy : Sorted ys) :
    (scan xs ys).covered ↔ xs ⊆ ys := by
  fun_induction scan xs ys with
  | case1 => simp
  | case2 => simp
  | case3 a as b bs lt ih =>
    simp [miss, List.cons_subset, skip lt hy]
  | case4 a as b bs ge lt ih =>
    simp only [advance, ih hx (List.pairwise_cons.mp hy).2]
    refine ⟨List.subset_cons_of_subset _, ?_⟩
    intro sub k mem
    exact (List.mem_cons.mp (sub mem)).resolve_left fun e => skip lt hx (e ▸ mem)
  | case5 a as b bs ge le ih =>
    have eq : b = a := by omega
    subst b
    simp only [hit, ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2]
    refine ⟨fun sub => List.cons_subset.mpr ⟨.head _, List.subset_cons_of_subset _ sub⟩, ?_⟩
    intro sub k mem
    exact (List.mem_cons.mp (sub (.tail a mem))).resolve_left
      (Nat.ne_of_gt ((List.pairwise_cons.mp hx).1 k mem))

theorem intersect {xs ys : Keys} (hx : Sorted xs) (hy : Sorted ys) (actual : Keys) :
    actual ⊆ (scan xs ys).common ↔ actual ⊆ xs ∧ actual ⊆ ys := by
  exact ⟨fun h => ⟨fun {_} hk => ((meet hx hy _).mp (h hk)).1,
    fun {_} hk => ((meet hx hy _).mp (h hk)).2⟩, fun h {_} hk =>
    (meet hx hy _).mpr ⟨h.1 hk, h.2 hk⟩⟩

variable {ι : Type} [DecidableEq ι]

def covers (cap : ι → Cap) (x : Term ι) (limit : Keys) : Bool :=
  match upper cap x with
  | none => false
  | some xs => (scan xs limit).covered

theorem covers_iff {cap : ι → Cap} {x : Term ι} {limit : Keys}
    (hx : ∀ xs, upper cap x = some xs → Sorted xs) (hl : Sorted limit) :
    covers cap x limit ↔ Capped cap x limit := by
  rw [capped_iff]
  cases e : upper cap x with
  | none => simp [covers, e]
  | some xs => simp [covers, e, coverage (hx _ e) hl]

def agrees (cap : ι → Cap) : Term ι → Term ι → Bool
  | .fixed a, .fixed b => decide (a = b)
  | .child i, .child j => decide (i = j) || (decide (cap i = some []) && decide (cap j = some []))
  | .child i, .fixed b | .fixed b, .child i => decide (cap i = some []) && decide (b = [])

def Canonical : Term ι → Prop
  | .fixed xs => Sorted xs
  | .child _ => True

private theorem nodup {xs : Keys} (h : Sorted xs) : xs.Nodup :=
  h.imp (fun ha => Nat.ne_of_lt ha)

theorem agrees_iff {cap : ι → Cap} {x y : Term ι} (hx : Canonical x) (hy : Canonical y) :
    agrees cap x y ↔ Same cap x y := by
  cases x <;> cases y
  · simp only [agrees, decide_eq_true_eq, fixed_same,
      ← List.perm_ext_iff_of_nodup (nodup hx) (nodup hy)]
    exact ⟨fun h => h ▸ .refl _, List.Perm.eq_of_pairwise
      (fun _ _ _ _ h h' => False.elim (Nat.lt_asymm h h')) hx hy⟩
  · simp only [agrees, Bool.and_eq_true, decide_eq_true_eq, ← mixed_same]
    exact ⟨fun h ξ ok k => (h ξ ok k).symm, fun h ξ ok k => (h ξ ok k).symm⟩
  · simp [agrees, mixed_same]
  · simp [agrees, child_same]

end Yulang.UnifiedInference.AssociatedRows
