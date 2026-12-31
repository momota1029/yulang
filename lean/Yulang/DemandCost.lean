import Yulang.DemandSchedule

/-!
# Minimum total number of scheduled checks

Cost counts every occurrence in a disjunction of conjunctions, even across
branches. It measures the plan, independently of evaluation order, caching,
and the cost of an individual question.
-/

namespace Yulang.Demand

open SignedStructural
open Inference (Comp)
open StructuralDecisions (checkSigned checkSigned_exact)

variable {d : Nat} {K : Type}
local notation "M" => model d K
local notation "T" => Ty d K
local notation "C" => Comp (model d K)

private theorem count_nonempty {α : Type} (xss : List (List α))
    (nonempty : ∀ xs ∈ xss, xs ≠ []) : xss.length ≤ xss.flatten.length := by
  induction xss with
  | nil => simp
  | cons xs rest ih =>
    have pos := List.length_pos_iff.mpr (nonempty xs (.head _))
    have tail := ih (fun ys mem => nonempty ys (.tail _ mem))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- Charge one question per branch, plus all further questions in a
distinguished branch. This works even when that branch is duplicated. -/
private theorem count_with_branch {α : Type} (xss : List (List α))
    (nonempty : ∀ xs ∈ xss, xs ≠ []) (xs : List α) (mem : xs ∈ xss) :
    xss.length + xs.length ≤ xss.flatten.length + 1 := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp mem
  have left := count_nonempty l (fun ys h => nonempty ys (List.mem_append.mpr (.inl h)))
  have right := count_nonempty r
    (fun ys h => nonempty ys (List.mem_append.mpr (.inr (.tail _ h))))
  simp only [List.length_cons, List.length_append, List.flatten_append, List.flatten_cons]
  omega

variable [DecidableEq K]

/-- Mutual coverage after forgetting effects suffices. The target list is
already an antichain, so any covering branch needs at least this many types. -/
private theorem count_cover (ds xs : List C)
    (above : ∀ p ∈ xs, ∃ t ∈ targets ds, Subtype t p.1)
    (below : ∀ t ∈ targets ds, ∃ p ∈ xs, Subtype p.1 t) :
    (targets ds).length ≤ xs.length := by
  have refl (a : T) : checkSigned a a = true :=
    (checkSigned_exact _ _).mpr (.refl _)
  have trans {a b c : T} (ab : checkSigned a b = true) (bc : checkSigned b c = true) :
      checkSigned a c = true :=
    (checkSigned_exact _ _).mpr
      (.trans ((checkSigned_exact _ _).mp ab) ((checkSigned_exact _ _).mp bc))
  have fixed : DemandFront.prune checkSigned (targets ds) = targets ds :=
    DemandFront.idempotent checkSigned _
  let projected : List T := xs.map Prod.fst
  have size : projected.length = xs.length := List.length_map _
  rw [← size, ← fixed]
  apply DemandFront.minimal checkSigned refl trans
  intro R up
  constructor
  · intro all t mem
    obtain ⟨p, hp, le⟩ := below t mem
    exact up (all p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)) ((checkSigned_exact _ _).mpr le)
  · intro all t mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    obtain ⟨u, hu, le⟩ := above p hp
    exact up (all u hu) ((checkSigned_exact _ _).mpr le)

/-- Even arbitrary alternative conjunctions need at least as many total
question occurrences if they agree for every upward-closed predicate. -/
theorem schedule_cost_minimal (v : Bool) (ε : Directed.Row d K)
    (ds : List C) (other : List (List C))
    (same : ∀ R : C → Prop, (∀ {x y}, R x → Comp.le M x y → R y) →
      ((∃ xs ∈ other, ∀ p ∈ xs, R p) ↔
        ∃ xs ∈ schedule v ε (targets ds), ∀ p ∈ xs, R p)) :
    (schedule v ε (targets ds)).flatten.length ≤ other.flatten.length := by
  have hne := targets_ne ds
  have spec (R : C → Prop) (up : ∀ {x y}, R x → Comp.le M x y → R y) :=
    (same R up).trans (schedule_iff v ε _ hne R up)
  -- An empty conjunction would accept even the constantly false predicate.
  have nonempty (xs) (mem : xs ∈ other) : xs ≠ [] := by
    rintro rfl
    have bad := (spec (fun _ => False) (fun h _ => h)).mp ⟨[], mem, by simp⟩
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    exact bad.elim id (fun h => h.2 t ht)
  have branches := schedule_minimal v ε ds other same
  unfold schedule at branches ⊢
  split at branches
  · rename_i single
    rw [ite_eq_left single]
    simpa using Nat.le_trans branches (count_nonempty other nonempty)
  rename_i both
  rw [ite_eq_right both]
  simp at both
  obtain ⟨rfl, many⟩ := both
  -- Demand-generated upper closure selects one competing branch. Its own
  -- upper closure must satisfy the separate demands, since accepting the
  -- meet would force the antichain to be a singleton.
  obtain ⟨xs, mem, above⟩ := (spec (fun p => ∃ t ∈ targets ds, Subtype t p.1)
    (fun ⟨t, ht, le⟩ step => ⟨t, ht, .trans le step.1⟩)).mpr
      (.inr ⟨rfl, fun t ht => ⟨t, ht, .refl _⟩⟩)
  have closed := (spec (fun p => ∃ q ∈ xs, Subtype q.1 p.1)
    (fun ⟨q, hq, le⟩ step => ⟨q, hq, .trans le step.1⟩)).mp
      ⟨xs, mem, fun p hp => ⟨p, hp, .refl _⟩⟩
  rcases closed with ⟨q, hq, le⟩ | ⟨_, below⟩
  · obtain ⟨t, ht, tq⟩ := above q hq
    have one := (targets_least_iff ds).mp ⟨t, ht, .trans tq le⟩
    omega
  have cover := count_cover ds xs above below
  have cost := count_with_branch other nonempty xs mem
  split at branches
  · rename_i empty
    rw [ite_eq_left empty]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    erw [List.length_map]
    change (targets ds).length ≤ other.flatten.length
    simp at branches
    omega
  · rename_i effects
    rw [ite_eq_right effects]
    simp only [List.flatten_cons, List.flatten_nil, List.length_append,
      List.length_cons, List.length_nil]
    erw [List.length_map]
    change 1 + (targets ds).length ≤ other.flatten.length
    simp at branches
    omega

end Yulang.Demand
