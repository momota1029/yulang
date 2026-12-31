import Yulang.DemandFront
import Yulang.StructuralDecisions

/-!
# Choosing between joint and separate demands

For a monomorphic definition, one result must meet all the demands within
the given effect budget. A polymorphic value admits a separate result per
demand, each with empty effects. Using top in the absence of demands ensures that an unused
definition still has to be checked. We characterize redundant alternatives
uniformly over upward-closed predicates on computations.
-/

namespace Yulang.Demand

open SignedStructural
open Inference (Comp)
open StructuralDecisions (checkSigned checkSigned_exact)

variable {d : Nat} {K : Type}
local notation "M" => model d K
local notation "T" => Ty d K
local notation "C" => Comp (model d K)

/-- A singleton needs no intersection node. -/
def meet : List T → T
  | [] => .top
  | [t] => t
  | t :: u :: ts => .inter t (meet (u :: ts))

theorem le_meet (a : T) (ts : List T) :
    Subtype a (meet ts) ↔ ∀ t ∈ ts, Subtype a t := by
  induction ts with
  | nil => exact ⟨fun _ _ h => (by cases h), fun _ => .top _⟩
  | cons t ts ih =>
    cases ts with
    | nil => simp [meet]
    | cons u ts =>
      rw [meet, List.forall_mem_cons, ← ih]
      exact StructuralBase.inter_is_meet _ _ _

section Targets

def requests (ds : List C) : List T :=
  match ds with
  | [] => [.top]
  | p :: ps => p.1 :: ps.map Prod.fst

theorem requests_iff (ds : List C) (R : T → Prop)
    (up : ∀ {x y}, R x → Subtype x y → R y) :
    (∀ t ∈ requests ds, R t) ↔ R .top ∧ ∀ p ∈ ds, R p.1 := by
  cases ds with
  | nil => simp [requests]
  | cons p ps =>
    erw [requests, List.forall_mem_cons, List.forall_mem_cons]
    erw [List.forall_mem_map]
    exact ⟨fun h => ⟨up h.1 (.top _), h⟩, And.right⟩

variable [DecidableEq K]

def targets (ds : List C) : List T :=
  DemandFront.prune checkSigned (requests ds)

theorem all_targets (ds : List C) (R : T → Prop)
    (up : ∀ {x y}, R x → Subtype x y → R y) :
    (∀ t ∈ targets ds, R t) ↔ R .top ∧ ∀ p ∈ ds, R p.1 := by
  have refl (t : T) : checkSigned t t = true :=
    (checkSigned_exact _ _).mpr (.refl _)
  have trans {x y z : T} (xy : checkSigned x y = true) (yz : checkSigned y z = true) :
      checkSigned x z = true :=
    (checkSigned_exact _ _).mpr
      (.trans ((checkSigned_exact _ _).mp xy) ((checkSigned_exact _ _).mp yz))
  unfold targets
  rw [DemandFront.all_iff checkSigned refl trans _ R
    (fun h le => up h ((checkSigned_exact _ _).mp le))]
  exact requests_iff ds R up

theorem targets_ne (ds : List C) : targets ds ≠ [] := by
  intro empty
  exact ((all_targets ds (fun _ => False) (fun h _ => h)).mp (by simp [empty])).1

end Targets

/-- A single shared check suffices exactly when one pure demand already
forces the meet. The converse uses the upward closure of the demands. -/
theorem poly_imp_mono_iff (ε : Directed.Row d K) (ts : List T) :
    (∀ R : C → Prop, (∀ {x y}, R x → Comp.le M x y → R y) →
      (∀ t ∈ ts, R (t, [])) → R (meet ts, ε)) ↔
    ∃ t ∈ ts, Subtype t (meet ts) := by
  constructor
  · intro h
    exact h (fun p => ∃ t ∈ ts, Subtype t p.1)
      (fun ⟨t, mem, ht⟩ le => ⟨t, mem, .trans ht le.1⟩)
      (fun t mem => ⟨t, mem, .refl _⟩)
  · rintro ⟨t, mem, ht⟩ R up all
    exact up (all t mem) ⟨ht, row_bottom _⟩

/-- A shared check entails all separate checks for every upward-closed
predicate precisely when its effect budget is below the empty row. -/
theorem mono_imp_poly_iff (ε : Directed.Row d K) (ts : List T) (hne : ts ≠ []) :
    (∀ R : C → Prop, (∀ {x y}, R x → Comp.le M x y → R y) →
      R (meet ts, ε) → ∀ t ∈ ts, R (t, [])) ↔
    RowLe ε [] := by
  constructor
  · intro h
    obtain ⟨t, mem⟩ := List.exists_mem_of_ne_nil ts hne
    exact h (fun p => RowLe ε p.2)
      (fun hx le o mem => le.2 o (hx o mem)) (row_refl _) t mem
  · intro empty R up mono t mem
    exact up mono ⟨(le_meet _ ts).mp (.refl _) t mem, empty⟩

theorem targets_least_iff [DecidableEq K] (ds : List C) :
    (∃ t ∈ targets ds, Subtype t (meet (targets ds))) ↔
    (targets ds).length = 1 := by
  have anti : (targets ds).Pairwise
      (fun a b => checkSigned a b = false ∧ checkSigned b a = false) :=
    DemandFront.antichain checkSigned _
  generalize targets ds = ts at *
  cases ts with
  | nil => simp
  | cons a ts =>
    cases ts with
    | nil => simp [meet, show Subtype a a from .refl _]
    | cons b ts =>
      constructor
      · rintro ⟨t, mem, ht⟩
        have low := (le_meet _ _).mp ht
        have sep := (List.pairwise_cons.mp anti).1
        rcases List.mem_cons.mp mem with rfl | rest
        · have lt := (checkSigned_exact _ _).mpr (low b (by simp))
          rw [(sep b (.head _)).1] at lt
          contradiction
        · have lt := (checkSigned_exact _ _).mpr (low a (.head _))
          rw [(sep t rest).2] at lt
          contradiction
      · simp

theorem targets_poly_imp_mono_iff [DecidableEq K] (ε : Directed.Row d K) (ds : List C) :
    (∀ R : C → Prop, (∀ {x y}, R x → Comp.le M x y → R y) →
      (∀ t ∈ targets ds, R (t, [])) → R (meet (targets ds), ε)) ↔
    (targets ds).length = 1 :=
  (poly_imp_mono_iff ε _).trans (targets_least_iff ds)

/-- Each inner list is a conjunction of required checks. The outer list
enumerates sufficient alternatives, omitting redundant checks. -/
def schedule (v : Bool) (ε : Directed.Row d K) (ts : List T) : List (List C) :=
  if !v || ts.length ≤ 1 then [[(meet ts, ε)]]
  else if ε.isEmpty then [ts.map (fun t => (t, []))]
  else [[(meet ts, ε)], ts.map (fun t => (t, []))]

theorem schedule_iff (v : Bool) (ε : Directed.Row d K) (ts : List T) (hne : ts ≠ [])
    (R : C → Prop) (up : ∀ {x y}, R x → Comp.le M x y → R y) :
    (∃ xs ∈ schedule v ε ts, ∀ p ∈ xs, R p) ↔
    R (meet ts, ε) ∨ v = true ∧ ∀ t ∈ ts, R (t, []) := by
  cases v with
  | false => simp [-Prod.forall, schedule]
  | true =>
    cases ts with
    | nil => contradiction
    | cons a ts =>
      cases ts with
      | nil =>
        simp [-Prod.forall, schedule, meet]
        exact fun ha => up ha ⟨.refl _, row_bottom _⟩
      | cons b ts =>
        cases ε with
        | nil =>
          have h := (mono_imp_poly_iff [] _ hne).mpr (row_refl _) R up
          simp [schedule, -Prod.forall]
          erw [List.forall_mem_map, List.forall_mem_cons, List.forall_mem_cons]
          simp at h
          exact (or_iff_right_of_imp h).symm
        | cons =>
          simp [schedule, -Prod.forall]
          erw [List.forall_mem_map, List.forall_mem_cons, List.forall_mem_cons]
          rfl

/-- No equivalent disjunction of conjunctions can use fewer alternatives,
even if the competing plan can choose arbitrary computations. This counts
alternatives only, not total checks, and quantifies over all upward-closed
predicates, not only those realized by expressions. -/
theorem schedule_minimal [DecidableEq K] (v : Bool) (ε : Directed.Row d K)
    (ds : List C) (other : List (List C))
    (same : ∀ R : C → Prop, (∀ {x y}, R x → Comp.le M x y → R y) →
      ((∃ xs ∈ other, ∀ p ∈ xs, R p) ↔
        ∃ xs ∈ schedule v ε (targets ds), ∀ p ∈ xs, R p)) :
    (schedule v ε (targets ds)).length ≤ other.length := by
  have hne := targets_ne ds
  have spec (R : C → Prop) (up : ∀ {x y}, R x → Comp.le M x y → R y) :=
    (same R up).trans (schedule_iff v ε _ hne R up)
  cases other with
  | nil =>
    obtain ⟨_, mem, _⟩ := (spec (fun _ => True) (fun _ _ => trivial)).mpr (.inl trivial)
    cases mem
  | cons xs rest =>
    unfold schedule
    split
    · simp
    split
    · simp
    rename_i both effects
    simp at both effects
    obtain ⟨rfl, many⟩ := both
    cases rest with
    | cons => simp
    | nil =>
      simp only [List.mem_singleton, exists_eq_left] at spec
      -- The upward closure of the sole alternative must itself satisfy
      -- one of the two branches. It then forces that branch for every R.
      have closed := (spec (fun p => ∃ q ∈ xs, Comp.le M q p)
        (fun ⟨q, mem, hq⟩ le =>
          ⟨q, mem, .trans hq.1 le.1, fun o h => le.2 o (hq.2 o h)⟩)).mp
        (fun p mem => ⟨p, mem, .refl _, row_refl _⟩)
      rcases closed with ⟨q, mem, le⟩ | ⟨_, poly⟩
      · have one : (targets ds).length = 1 := by
          apply (targets_poly_imp_mono_iff ε ds).mp
          intro R up all
          exact up ((spec R up).mpr (.inr ⟨trivial, all⟩) q mem) le
        omega
      · have empty : RowLe ε [] := by
          apply (mono_imp_poly_iff ε _ hne).mp
          intro R up mono t mem
          obtain ⟨q, hq, le⟩ := poly t mem
          exact up ((spec R up).mpr (.inl mono) q hq) le
        cases ε with
        | nil => contradiction
        | cons => cases empty _ (.head _)

end Yulang.Demand
