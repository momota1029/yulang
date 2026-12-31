import Yulang.StructuralDecisions

/-!
# Structural work of the adaptive comparison

One unit accounts for a focused call or one head of a preview or
batch traversal. Charge the entire allowance twice, even in a round
that needs only its preview. Equality, allocating lists and the work
of comparing rows or looking up fields are separate costs.
-/

namespace Yulang.StructuralDecisions.Batch

open SignedStructural Focus
variable {d : Nat} {K : Type u}
local notation "T" => Ty d K

theorem RowFree.available {t : T} (ok : RowFree t) (n : Nat) :
    limit t n ≠ .unsupported := by
  induction t generalizing n with
  | record | emptyRecord => exact False.elim ok
  | pair x y l r | union x y l r | inter x y l r =>
    cases n with
    | zero => simp [limit]
    | succ n =>
      rw [limit]
      cases eq : limit x n with
      | fits m => exact r ok.2 m
      | exhausted => intro h; cases h
      | unsupported => exact (l ok.1 n eq).elim
  | arrow x u y v l r =>
    obtain ⟨rfl, rfl, hx, hy⟩ := ok
    cases n with
    | zero => simp [limit]
    | succ n =>
      rw [limit]
      cases eq : limit x n with
      | fits m => exact r hy m
      | exhausted => intro h; cases h
      | unsupported => exact (l hx n eq).elim
  | variant i x ih => cases n <;> first | exact ih ok _ | simp [limit]
  | _ => cases n <;> simp [limit]

theorem preview_fit (a b : T) (n r : Nat) (hit : preview a b n = .fits r) :
    n = nodes a + nodes b + r := by
  unfold preview at hit
  split at hit
  · rename_i k e
    have := ((limit_fit a n k).mp e).2
    have := ((limit_fit b k r).mp hit).2
    omega
  · rename_i no
    exact (no _ hit).elim

theorem preview_available {a b : T} (l : RowFree a) (r : RowFree b) (n : Nat) :
    preview a b n ≠ .unsupported := by
  unfold preview
  split
  · exact r.available _
  · exact l.available _

variable [DecidableEq K]

theorem terminal (a b : T) (n : Nat) :
    ∃ k ≤ allowances a b n, trial a b k = some (choose a b n) := by
  rw [allowances.eq_def, choose.eq_def]
  split
  · exact ⟨n, Nat.le_refl _, by assumption⟩
  · obtain ⟨k, le, e⟩ := terminal a b (2*n+1)
    exact ⟨k, by omega, e⟩
termination_by nodes a + nodes b - n
decreasing_by
  have := trial_more a b n (by assumption)
  omega

/-- A pure regular job uses either a completed probe or a successful
batch decision. In particular no focused restart is needed. -/
theorem terminal_regular {a b : T} (pa : Regular true a) (pb : Regular false b)
    (l : RowFree a) (r : RowFree b) (n : Nat) :
    (∃ ans, choose a b n = .quick ans) ∨
      (choose a b n = .batch ∧ (∃ ans, tryCheck a b = some ans) ∧
        fullVisits ⟨[a], [b]⟩ ≤ allowances a b n) := by
  obtain ⟨k, le, e⟩ := terminal a b n
  unfold trial at e
  split at e
  · rename_i left h
    obtain ⟨ans, hit, _, cost⟩ := regular_bound pa pb
    have := preview_fit _ _ _ _ h
    exact .inr ⟨(Option.some.inj e).symm, ⟨ans, hit⟩, by omega⟩
  · rename_i h
    exact False.elim (preview_available l r k h)
  · obtain ⟨x, _, eq⟩ := Option.map_eq_some_iff.mp e
    exact .inl ⟨_, eq.symm⟩

def charge (a b : T) : Nat :=
  match scan probe a b 7 with
  | some _ => 7
  | none => 7 + 2 * allowances a b 15 +
    match choose a b 15 with
    | .quick _ => 0
    | .batch => fullVisits ⟨[a], [b]⟩
    | .direct => (scan counted a b).calls

theorem charge_le {a b : T} (pa : Regular true a) (pb : Regular false b)
    (l : RowFree a) (r : RowFree b) :
    charge a b ≤ 7 + 3 * max 15 (4 * min (nodes a + nodes b) (scan counted a b).calls) := by
  have bound := allowances_le a b 15
  unfold charge
  split
  · omega
  · rcases terminal_regular pa pb l r 15 with ⟨ans, ok⟩ | ⟨ok, _, size⟩
    · rw [ok]; simp only; omega
    · rw [ok]; simp only; omega

end Yulang.StructuralDecisions.Batch
