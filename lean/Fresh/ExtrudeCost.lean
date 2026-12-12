import Fresh.Extrude

/-!
Sizes of the finite inequality systems in Direct and Shared, before solving.
Count the defining assignment once, even with no uses. Each original local
edge is retained for every assignment. A plan adds one outer variable per key,
one bridge per key and assignment, and one shared inequality per port or copy.
-/
namespace Fresh.Extrude

structure Size where
  proxies : Nat
  inequalities : Nat
  deriving DecidableEq, Repr

def directSize (b : Problem) (uses : Nat) : Size :=
  ⟨0, (uses + 1) * (b.bounds.length + b.ports.length)⟩

def sharedSize (b : Problem) (uses : Nat) (p : Plan) : Size :=
  ⟨p.keys.length, (uses + 1) * (b.bounds.length + p.keys.length) +
    b.ports.length + p.copies.length⟩

private theorem unique (xs : List Key) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | k :: ks =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, unique _⟩
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem keys_unique (b : Problem) : (extrude b).keys.Nodup := unique _

private theorem length_le {xs ys : List Key} (h : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h
    have shorter : (ys.filter (· != k)).length < ys.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨k, sub List.mem_cons_self, by simp⟩
    apply Nat.lt_of_le_of_lt (ih rest _) shorter
    intro i hi
    have ne : i ≠ k := fun e => fresh (e ▸ hi)
    exact List.mem_filter.mpr ⟨sub (List.mem_cons_of_mem k hi), by simp [ne]⟩

/-- The boundary-only plan uses the fewest proxies among plans with a
    separate bridge for every distinct signed slot at the boundary. -/
theorem fewest_keys (b : Problem) (p : Plan) (cover : b.roots ⊆ p.keys) :
    (boundaryOnly b).keys.length ≤ p.keys.length :=
  length_le (unique b.roots) fun _ h => cover (List.mem_eraseDups.mp h)

private theorem covers (b : Problem) : b.roots ⊆ (extrude b).keys := by
  intro k hk
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
  exact (keys_exact _ _).mpr (.port p hp)

theorem boundary_size (b : Problem) (uses : Nat) :
    (sharedSize b uses (boundaryOnly b)).proxies ≤ (sharedSize b uses (extrude b)).proxies ∧
    (sharedSize b uses (boundaryOnly b)).inequalities ≤
      (sharedSize b uses (extrude b)).inequalities := by
  have h := fewest_keys b _ (covers b)
  exact ⟨h, Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)) _)
    (Nat.zero_le _)⟩

/-- To save inequalities, the ports saved at uses must pay for all
    bridges (including the definition) and all copied bounds. -/
theorem smaller_iff (b : Problem) (uses : Nat) (p : Plan) :
    (sharedSize b uses p).inequalities < (directSize b uses).inequalities ↔
      (uses + 1) * p.keys.length + p.copies.length < uses * b.ports.length := by
  simp only [sharedSize, directSize, Nat.mul_add]
  rw [Nat.succ_mul uses b.ports.length, Nat.add_right_comm _ b.ports.length,
      Nat.add_assoc _ _ p.copies.length, Nat.add_assoc, Nat.add_lt_add_iff_left,
      Nat.add_lt_add_iff_right]

/-- If no signed slot occurs twice, extrusion cannot reduce this count. -/
theorem no_reuse (b : Problem) (uses : Nat) (h : b.roots.Nodup) :
    (directSize b uses).inequalities + b.ports.length ≤
      (sharedSize b uses (extrude b)).inequalities := by
  have le : b.ports.length ≤ (extrude b).keys.length := by
    simpa [Problem.roots] using length_le h (covers b)
  exact Nat.le_trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left le _)) _)
    (Nat.le_add_right _ _)

end Fresh.Extrude
