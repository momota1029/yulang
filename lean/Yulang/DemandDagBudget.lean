import Yulang.DemandDagDischarge

/-!
# Register expansions in a conjunctive projection

Each successful miss removes at least one entry from a finite budget
of register demands. The list may repeat entries. No ordering of the
registers is required, even though a miss is recorded only *after*
walking its projection. To justify this last point we use both directions
of the dependency relation.

The bound counts expansions. It excludes the costs of constructing and
walking individual projections and of consulting the register table.
-/

namespace Yulang.Demand.Interface.Dag

variable {d : Nat} {K ι : Type}

local notation "P" => Port (ι ⊕ Nat) d K
local notation "A" => Test (ι ⊕ Nat) d K
local notation "D" => List (Nat × Need d K)
local notation "F" => Nat → Need d K → Prop

def Conjunctive {α : Type} : Circuit α → Prop
  | .both p q => Conjunctive p ∧ Conjunctive q
  | .either _ _ => False
  | _ => True

/-- Only upper tests on registers can consume the budget. -/
def Requires (q : Circuit A) (f : F) : Prop :=
  ∀ i x, Need.atReg i x ∈ q.atoms → f i x

def Covered (B : D) (q : Circuit A) : Prop :=
  Conjunctive q ∧ Requires q (fun i x => (i, x) ∈ B)

variable [DecidableEq K]

def remaining (B : D) (s : Seen d K) : Nat :=
  (B.filter fun z => !s.has z.1 z.2).length

namespace Budget

variable {B : List (Nat × Need d K)} {i : Nat} {x : Need d K}
  {lookup : Nat → Option (Port (ι ⊕ Nat) d K)} {s t u : Seen d K}

private theorem has_other {j : Nat} {y : Need d K} (ne : (i, x) ≠ (j, y)) :
    (s.add i x).has j y = s.has j y := by
  rw [Bool.eq_iff_iff, Seen.has_add_iff]
  exact or_iff_right (fun eq => ne (Prod.ext eq.1 eq.2).symm)

private theorem remaining_other (notIn : (i, x) ∉ B) :
    remaining B (s.add i x) = remaining B s := by
  apply congrArg List.length
  apply List.filter_congr
  intro z mem
  exact congrArg Bool.not (has_other (fun eq => notIn (eq.symm ▸ mem)))

theorem remaining_add (mem : (i, x) ∈ B) (miss : ¬s.has i x = true) :
    remaining B (s.add i x) < remaining B s ∧
    (B.Nodup → remaining B (s.add i x) + 1 = remaining B s) := by
  induction B with
  | nil => contradiction
  | cons z zs ih =>
    by_cases eq : (i, x) = z
    · subst z
      have le : remaining zs (s.add i x) ≤ remaining zs s := by
        by_cases also : (i, x) ∈ zs
        · exact Nat.le_of_lt (ih also).1
        · exact Nat.le_of_eq (remaining_other also)
      constructor
      · simpa [remaining, Seen.has_add, miss, Nat.lt_succ_iff] using le
      · intro nd
        have eq := remaining_other (s := s) (List.nodup_cons.mp nd).1
        simpa [remaining, Seen.has_add, miss] using eq
    · obtain ⟨j, y⟩ := z
      obtain ⟨lt, tight⟩ := ih ((List.mem_cons.mp mem).resolve_left eq)
      have same := has_other (s := s) eq
      constructor
      · cases h : s.has j y <;> simp [remaining, same, h] at lt ⊢ <;> omega
      · intro nd
        have := tight (List.nodup_cons.mp nd).2
        cases h : s.has j y <;> simp [remaining, same, h] at this ⊢ <;> omega

omit [DecidableEq K] in
theorem requires_both {p q : Circuit A} {f : F} :
    Requires (.both p q) f ↔ Requires p f ∧ Requires q f := by
  simp only [Requires, Circuit.atoms_both, List.mem_append]
  exact ⟨fun h => ⟨fun i x m => h i x (.inl m), fun i x m => h i x (.inr m)⟩,
    fun ⟨l, r⟩ i x m => Or.elim m (l i x) (r i x)⟩

omit [DecidableEq K] in
theorem requires_reg {f : F} :
    Requires (ι := ι) (.atom (Need.atReg i x)) f ↔ f i x := by
  refine ⟨fun h => h i x List.mem_cons_self, ?_⟩
  intro h j y eq
  cases x <;> cases y <;> simp [Need.atReg] at eq <;>
    obtain ⟨rfl, rfl⟩ := eq <;> exact h

def Includes (s : Seen d K) (f : F) : Prop := ∀ i x, s.has i x = true → f i x

/-- Facts obtainable from the starting table without adding the
distinguished demand. -/
inductive Avoid (lookup : Nat → Option P) (s : Seen d K)
    (blocked : Nat × Need d K) : Nat → Need d K → Prop
  | hit {i : Nat} {x : Need d K} : s.has i x = true → Avoid lookup s blocked i x
  | expand {i : Nat} {x : Need d K} {p : P} : (i, x) ≠ blocked → lookup i = some p →
      (∀ j y, Need.atReg j y ∈ (Need.project x p).atoms → Avoid lookup s blocked j y) →
      Avoid lookup s blocked i x

/-- `build` propagates facts from dependencies to the tests that
requested them. Conversely, `follow` propagates facts from the
requests down to all the entries inserted by the walk. -/
structure Progress (lookup : Nat → Option P) (B : D) (q : Circuit A)
    (s t : Seen d K) (n : Nat) : Prop where
  pays : n + remaining B t ≤ remaining B s
  exact_cost : B.Nodup → n + remaining B t = remaining B s
  mono : Includes s (fun i x => t.has i x = true)
  build : ∀ f : F, Includes s f →
    (∀ i x p, lookup i = some p → Requires (Need.project x p) f → f i x) →
    Requires q f ∧ Includes t f
  follow : ∀ f : F, Includes s f →
    (∀ i x p, lookup i = some p → (¬s.has i x = true) → f i x →
      Requires (Need.project x p) f) →
    Requires q f → Includes t f

variable {p : Port (ι ⊕ Nat) d K} {n m : Nat} {q r : Circuit (Test (ι ⊕ Nat) d K)}

/-- If the projection touched its own pending demand, that demand
would have to be both necessary and unnecessary to build the projection. -/
theorem Progress.fresh (h : Progress lookup B (x.project p) s u n)
    (get : lookup i = some p) (miss : ¬s.has i x = true) : ¬u.has i x = true := by
  let f := Avoid lookup s (i, x)
  have init : Includes s f := fun _ _ hit => .hit hit
  -- If a child were unavailable, closing under the blocked expansion
  -- would be vacuous. Then `build` would supply every child anyway.
  have ready : Requires (x.project p) f := by
    by_cases blocked : Requires (x.project p) f
    · exact blocked
    refine (h.build f init ?_).1
    intro j y a ha deps
    refine .expand ?_ ha deps
    rintro eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain rfl := Option.some.inj (ha.symm.trans get)
    exact blocked deps
  have valid : Includes u f := by
    refine h.follow f init ?_ ready
    intro j y a ha notHit good
    cases good with
    | hit hit => exact (notHit hit).elim
    | expand _ defn deps =>
      obtain rfl := Option.some.inj (ha.symm.trans defn)
      exact deps
  intro hit
  cases valid i x hit with
  | hit old => exact miss old
  | expand ne _ _ => exact ne rfl

theorem Progress.idle (holds : ∀ f : F, Includes s f → Requires q f) :
    Progress lookup B q s s 0 where
  pays := by simp
  exact_cost := by simp
  mono := fun _ _ h => h
  build := fun f init _ => ⟨holds f init, init⟩
  follow := fun _ init _ _ => init

theorem Progress.both (l : Progress lookup B q s u n) (rgt : Progress lookup B r u t m) :
    Progress lookup B (.both q r) s t (n + m) where
  pays := by have := l.pays; have := rgt.pays; omega
  exact_cost := by
    intro nd
    rw [Nat.add_assoc, rgt.exact_cost nd, l.exact_cost nd]
  mono := fun i x h => rgt.mono i x (l.mono i x h)
  build := by
    intro f init add
    obtain ⟨left, mid⟩ := l.build f init add
    obtain ⟨right, last⟩ := rgt.build f mid add
    exact ⟨requires_both.mpr ⟨left, right⟩, last⟩
  follow := by
    intro f init down all
    obtain ⟨left, right⟩ := requires_both.mp all
    exact rgt.follow f (l.follow f init down left)
      (fun i x a get nh => down i x a get (fun h => nh (l.mono i x h))) right

theorem includes_add {f : F} (h : Includes s f) (hx : f i x) : Includes (s.add i x) f := by
  intro j y hit
  rcases (Seen.has_add_iff ..).mp hit with ⟨rfl, rfl⟩ | old
  · exact hx
  · exact h j y old

theorem Progress.expand (h : Progress lookup B (x.project p) s u n)
    (mem : (i, x) ∈ B) (get : lookup i = some p) (miss : ¬s.has i x = true) :
    Progress lookup B (.atom (x.atReg i)) s (u.add i x) (n + 1) where
  pays := by
    have := (remaining_add mem (h.fresh get miss)).1
    have := h.pays
    omega
  exact_cost := by
    intro nd
    have := (remaining_add mem (h.fresh get miss)).2 nd
    have := h.exact_cost nd
    omega
  mono := fun j y hit => Seen.has_mono (h.mono j y hit)
  build := by
    intro f init add
    obtain ⟨deps, valid⟩ := h.build f init add
    have ok := add i x p get deps
    exact ⟨requires_reg.mpr ok, includes_add valid ok⟩
  follow := by
    intro f init down all
    have ok := requires_reg.mp all
    exact includes_add (h.follow f init down (down i x p get miss ok)) ok

local notation "T" => Test ι d K
local notation "R" => Option (Circuit T × Seen d K × Nat)

variable {z : Circuit (Test ι d K)} {a : Test (ι ⊕ Nat) d K}

/-- A successful hit may skip its dependencies. A miss must finish
its projection before the post-add can pay for this step. -/
theorem route_progress {onMiss : Nat → Need d K → Seen d K → R}
    (spec : ∀ i x s z t n, (i, x) ∈ B → (¬s.has i x = true) →
      onMiss i x s = some (z, t, n) → Progress lookup B (.atom (x.atReg i)) s t n)
    (hq : Covered B (.atom a)) (found : route onMiss a s = some (z, t, n)) :
    Progress lookup B (.atom a) s t n := by
  have reg (i : Nat) (x : Need d K) (cover : Covered (ι := ι) B (.atom (x.atReg i)))
      (ok : visit onMiss i x s = some (z, t, n)) :
      Progress lookup B (.atom (x.atReg i)) s t n := by
    unfold visit at ok
    split at ok
    · rename_i hit
      cases ok
      exact .idle fun _ init => requires_reg.mpr (init i x hit)
    · rename_i miss
      exact spec i x s z t n (requires_reg.mp cover.2) miss ok
  cases a with
  | lo j c =>
    cases j with
    | inl j =>
      cases found
      apply Progress.idle
      intro f _ i x mem
      cases x <;> simp [Need.atReg] at mem
    | inr j => cases found
  | value j ty =>
    cases j with
    | inl j =>
      cases found
      apply Progress.idle
      intro f _ i x mem
      cases x <;> simp [Need.atReg] at mem
    | inr j => exact reg j (.value ty) hq found
  | row j row =>
    cases j with
    | inl j =>
      cases found
      apply Progress.idle
      intro f _ i x mem
      cases x <;> simp [Need.atReg] at mem
    | inr j => exact reg j (.row row) hq found

theorem walk_progress {f : A → Seen d K → R}
    (spec : ∀ a s z t n, Covered B (.atom a) → f a s = some (z, t, n) →
      Progress lookup B (.atom a) s t n)
    (hq : Covered B q) (found : walk f q s = some (z, t, n)) :
    Progress lookup B q s t n := by
  induction q generalizing s z t n with
  | yes | no =>
    cases found
    apply Progress.idle
    intro g _ i x mem
    simp at mem
  | either p q => exact False.elim hq.1
  | atom a => exact spec _ _ _ _ _ hq found
  | both p q left right =>
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      pure, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨l, u, nl, hl, r, v, nr, hr, rfl, rfl, rfl⟩ := found
    obtain ⟨hp, hq'⟩ := requires_both.mp hq.2
    exact (left ⟨hq.1.1, hp⟩ hl).both (right ⟨hq.1.2, hq'⟩ hr)

theorem discharge_progress (closed : ∀ i x, (i, x) ∈ B → ∀ a, lookup i = some a →
      Covered B (Need.project x a))
    {fuel : Nat} (hq : Covered B q)
    (found : walk (step lookup fuel) q s = some (z, t, n)) :
    Progress lookup B q s t n := by
  induction fuel generalizing q s z t n with
  | zero =>
    rw [step] at found
    refine walk_progress ?_ hq found
    intro a s z t n
    apply route_progress
    intro i x s z t n _ _ impossible
    cases impossible
  | succ fuel ih =>
    rw [step] at found
    refine walk_progress ?_ hq found
    intro a s z t n
    apply route_progress
    intro i x s z t n mem miss ok
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      pure, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨p, hp, r, u, m, hr, rfl, rfl, rfl⟩ := ok
    exact (ih (closed i x mem p hp) hr).expand mem hp miss

end Budget

/-- A register demand may occur arbitrarily often. It costs at most
one expansion in a successful conjunctive discharge, regardless of
the amount of sharing or of the order in which registers are named. -/
theorem discharge_work_le {lookup : Nat → Option P} {fuel : Nat}
    {q : Circuit A} {r : Circuit (Test ι d K)} {s : Seen d K} {n : Nat}
    (B : D) (cover : Covered B q)
    (closed : ∀ i x, (i, x) ∈ B → ∀ p, lookup i = some p → Covered B (Need.project x p))
    (found : discharge lookup fuel q = some (r, s, n)) : n ≤ B.length := by
  have h := (Budget.discharge_progress closed cover found).pays
  exact Nat.le_trans (Nat.le_add_right n _) (Nat.le_trans h (List.length_filter_le _ _))

/-- With a duplicate-free budget, the work is exactly the number of
entries in the budget that were installed in the final table. -/
theorem discharge_work_eq {lookup : Nat → Option P} {fuel : Nat}
    {q : Circuit A} {r : Circuit (Test ι d K)} {s : Seen d K} {n : Nat}
    (B : D) (distinct : B.Nodup) (cover : Covered B q)
    (closed : ∀ i x, (i, x) ∈ B → ∀ p, lookup i = some p → Covered B (Need.project x p))
    (found : discharge lookup fuel q = some (r, s, n)) :
    n = (B.filter fun z => s.has z.1 z.2).length := by
  have h := (Budget.discharge_progress closed cover found).exact_cost distinct
  have all := (List.filter_append_perm (fun z => s.has z.1 z.2) B).length_eq
  rw [List.length_append] at all
  have start : remaining B Seen.empty = B.length := by simp [remaining, Seen.has_empty]
  rw [start] at h
  exact Nat.add_right_cancel (h.trans all.symm)

end Yulang.Demand.Interface.Dag
