import Yulang.DemandResult
import Yulang.DemandPlan

/-!
# Finite choices for lambda demands

An actual arrow below an intersection must use the same argument and
result in both comparisons. Combining two alternatives therefore joins
the required arguments and meets the permitted results. An unconstrained
arrow absorbs a union and contributes no extra bound to an intersection.
An unrestricted result row still needs a witness.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralDecisions (Comparison)

variable {d : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M
local notation "T" => Ty d K

private def joinArg (a b : C) : C := (.union a.1 b.1, (M).join a.2 b.2)

private theorem joinArg_iff (a b p : C) :
    Comp.le M (joinArg a b) p ↔ Comp.le M a p ∧ Comp.le M b p := by
  constructor
  · rintro ⟨ht, hr⟩
    exact ⟨⟨.trans (.unionLeft _ _) ht, fun o h => hr o (row_join_left _ _ o h)⟩,
      ⟨.trans (.unionRight _ _) ht, fun o h => hr o (row_join_right _ _ o h)⟩⟩
  · rintro ⟨ha, hb⟩
    exact ⟨.unionElim ha.1 hb.1, row_join_least ha.2 hb.2⟩

variable [DecidableEq K]

private def commonRow (r s : Directed.Row d K) : Directed.Row d K :=
  r.filter fun o => decide (o ∈ s)

private theorem inCommon (r s : Directed.Row d K) (o : Directed.Occurrence d K) :
    o ∈ commonRow r s ↔ o ∈ r ∧ o ∈ s := by
  simp [commonRow]

private def meetResult (a b : C) : C := (.inter a.1 b.1, commonRow a.2 b.2)

private theorem meetResult_iff (a b q : C) :
    Comp.le M q (meetResult a b) ↔ Comp.le M q a ∧ Comp.le M q b := by
  constructor
  · rintro ⟨ht, hr⟩
    exact ⟨⟨.trans ht (.interLeft _ _), fun o h => ((inCommon _ _ o).mp (hr o h)).1⟩,
      ⟨.trans ht (.interRight _ _), fun o h => ((inCommon _ _ o).mp (hr o h)).2⟩⟩
  · rintro ⟨ha, hb⟩
    exact ⟨.interIntro ha.1 hb.1, fun o h => (inCommon _ _ _).mpr ⟨ha.2 o h, hb.2 o h⟩⟩

private def combine (x y : C × C) : C × C :=
  (joinArg x.1 y.1, meetResult x.2 y.2)

private def fits (p q : C) (x : C × C) : Prop :=
  Comp.le M x.1 p ∧ Comp.le M q x.2

private theorem fits_combine (p q : C) (x y : C × C) :
    fits p q (combine x y) ↔ fits p q x ∧ fits p q y := by
  simp only [fits, combine, joinArg_iff, meetResult_iff]
  exact and_and_and_comm

private def either (l r : Option (List (C × C))) : Option (List (C × C)) :=
  match l, r with
  | some xs, some ys => some (xs ++ ys)
  | _, _ => none

private def together (l r : Option (List (C × C))) : Option (List (C × C)) :=
  match l, r with
  | none, _ => r
  | _, none => l
  | some xs, some ys => some (xs.flatMap fun x => ys.map (combine x))

private def acceptsArrow (p q : C) : Option (List (C × C)) → Prop
  | none => True
  | some xs => ∃ x ∈ xs, fits p q x

omit [DecidableEq K] in
private theorem accepts_either (p q : C) (l r : Option (List (C × C))) :
    acceptsArrow p q (either l r) ↔ acceptsArrow p q l ∨ acceptsArrow p q r := by
  cases l <;> cases r <;>
    simp [either, acceptsArrow, List.mem_append, or_and_right, exists_or]

private theorem accepts_together (p q : C) (l r : Option (List (C × C))) :
    acceptsArrow p q (together l r) ↔ acceptsArrow p q l ∧ acceptsArrow p q r := by
  cases l with
  | none => simp [together, acceptsArrow]
  | some xs =>
    cases r with
    | none => simp [together, acceptsArrow]
    | some ys =>
      constructor
      · rintro ⟨z, hz, h⟩
        obtain ⟨x, hx, inner⟩ := List.mem_flatMap.mp hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp inner
        obtain ⟨a, b⟩ := (fits_combine ..).mp h
        exact ⟨⟨x, hx, a⟩, ⟨y, hy, b⟩⟩
      · rintro ⟨⟨x, hx, a⟩, ⟨y, hy, b⟩⟩
        exact ⟨combine x y, List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩,
          (fits_combine ..).mpr ⟨a, b⟩⟩

private def gather : T → Option (List (C × C))
  | .top => none
  | .arrow a r b u => some [((a, r), (b, u))]
  | .union x y => either (gather x) (gather y)
  | .inter x y => together (gather x) (gather y)
  | _ => some []


omit [DecidableEq K] in
private theorem incl_trans {r s u : Directed.Row d K} (h : RowLe r s) (k : RowLe s u) :
    RowLe r u := fun o ho => k o (h o ho)

private theorem gather_iff (a b t : T) (r u : Directed.Row d K) :
    Subtype (.arrow a r b u) t ↔ acceptsArrow (a, r) (b, u) (gather t) := by
  induction t with
  | top => exact ⟨fun _ => trivial, fun _ => .top _⟩
  | union x y left right =>
    rw [gather, accepts_either, ← left, ← right]
    constructor
    · intro h
      cases Comparison.complete (leRow := @RowLe d K) incl_trans h with
      | unionLeft h => exact .inl h.sound
      | unionRight h => exact .inr h.sound
      | record shape => cases shape
    · rintro (h | h)
      · exact .trans h (.unionLeft _ _)
      · exact .trans h (.unionRight _ _)
  | inter x y left right =>
    rw [gather, accepts_together, ← left, ← right]
    exact StructuralBase.inter_is_meet _ _ _
  | arrow x s y v =>
    rw [gather, acceptsArrow]
    simp only [List.mem_singleton, exists_eq_left]
    constructor
    · intro h
      cases Comparison.complete (leRow := @RowLe d K) incl_trans h with
      | refl => exact ⟨⟨.refl _, row_refl _⟩, .refl _, row_refl _⟩
      | arrow input ri output ro => exact ⟨⟨input.sound, ri⟩, output.sound, ro⟩
      | record shape => cases shape
    · rintro ⟨input, output⟩
      exact .arrow input.1 input.2 output.1 output.2
  | base | bottom | pair | emptyRecord | record | variant =>
    simp only [gather, acceptsArrow, List.not_mem_nil, false_and, exists_false, iff_false]
    intro h
    cases Comparison.complete (leRow := @RowLe d K) incl_trans h with
    | record shape => cases shape

/-- No options means the target excludes every arrow. An unrestricted
target gives the singleton `[none]`, including when it absorbs a union. -/
def arrowOptions (t : T) : List (Option (C × C)) :=
  match gather t with
  | none => [none]
  | some xs => xs.map some

private theorem options_fit (p q : C) (t : T) :
    Subtype (Comp.arrow M p q) t ↔ ∃ opt ∈ arrowOptions t,
      match opt with | some x => fits p q x | none => True := by
  rw [show Subtype (Comp.arrow M p q) t ↔ acceptsArrow p q (gather t)
    from gather_iff p.1 q.1 t p.2 q.2]
  unfold arrowOptions
  cases gather t with
  | none => simp [acceptsArrow]
  | some xs =>
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨some x, List.mem_map.mpr ⟨x, hx, rfl⟩, h⟩
    · rintro ⟨opt, hopt, h⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hopt
      exact ⟨x, hx, h⟩


theorem arrowOptions_iff {s : Op → Signature (model d K) K}
    {Γ : List (Binding (model d K) Op K (Fin d))}
    {x : Expr Op K (Fin d)} {c : C} :
    Typing M V s Γ (.lam x) c ↔ ∃ opt ∈ arrowOptions c.1,
      match opt with
      | some (a, b) => Typing M V s (.mono a :: Γ) x b
      | none => ∃ r : Directed.Row d K, Typing M V s (.mono (.bottom, []) :: Γ) x (.top, r) := by
  have narrow {a b p : C} (le : Comp.le M a p) (h : Typing M V s (.mono p :: Γ) x b) :
      Typing M V s (.mono a :: Γ) x b :=
    (infer_exact ..).mp (narrow_close le ((infer_exact ..).mpr h))
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨p, q, h, sub⟩
    obtain ⟨opt, mem, ok⟩ := (options_fit p q c.1).mp sub.1
    refine ⟨opt, mem, ?_⟩
    rcases opt with _ | ⟨a, b⟩
    · exact ⟨q.2, widen (narrow ⟨.bottom _, row_bottom _⟩ h) ⟨.top _, row_refl _⟩⟩
    · change Comp.le M a p ∧ Comp.le M q b at ok
      exact widen (narrow ok.1 h) ok.2
  · rintro ⟨_ | ⟨a, b⟩, mem, h⟩
    · obtain ⟨r, hr⟩ := h
      exact ⟨(.bottom, []), (.top, r), hr, (options_fit ..).mpr ⟨none, mem, trivial⟩, row_bottom _⟩
    · exact ⟨a, b, h, (options_fit ..).mpr
        ⟨some (a, b), mem, ⟨.refl _, row_refl _⟩, .refl _, row_refl _⟩, row_bottom _⟩

/-- Compile each subtree once. The two degenerate cases allow an empty
intersection or an unrestricted union to discard the other subtree before
any selections are made. -/
private inductive ArrowGen (α : Type) where
  | any
  | empty
  | choices (run : ((α × α) → Plan α) → Plan α)

private def branchArrow : ArrowGen C → ArrowGen C → ArrowGen C
  | .any, _ | _, .any => .any
  | .empty, r => r
  | l, .empty => l
  | .choices f, .choices g => .choices fun k => .fork fun b => if b then f k else g k

private def crossArrow : ArrowGen C → ArrowGen C → ArrowGen C
  | .empty, _ | _, .empty => .empty
  | .any, r => r
  | l, .any => l
  | .choices f, .choices g => .choices fun k => f fun a => g fun b => k (combine a b)

private def compileArrow : T → ArrowGen C
  | .top => .any
  | .arrow a r b u => .choices fun k => k ((a, r), (b, u))
  | .union x y => branchArrow (compileArrow x) (compileArrow y)
  | .inter x y => crossArrow (compileArrow x) (compileArrow y)
  | _ => .empty

/-- The generator enumerates alternatives on demand. In particular,
intersection builds a continuation instead of the list of all pairs. -/
def chooseArrow (t : T) (k : Option (C × C) → Plan C) : Plan C :=
  match compileArrow t with
  | .any => k none
  | .empty => .no
  | .choices run => run fun x => k (some x)

private inductive Enumerates {α : Type} (E : Env α) :
    ArrowGen α → Option (List (α × α)) → Prop where
  | any : Enumerates E .any none
  | empty : Enumerates E .empty (some [])
  | choices {run : ((α × α) → Plan α) → Plan α} {xs : List (α × α)} :
      (∀ k, Plan.Holds E (run k) ↔ ∃ x ∈ xs, Plan.Holds E (k x)) →
      Enumerates E (.choices run) (some xs)

variable {E : Env (Comp (model d K))}
  {f g : ArrowGen (Comp (model d K))}
  {xs ys : Option (List (Comp (model d K) × Comp (model d K)))}

omit [DecidableEq K] in
private theorem enum_branch (hf : Enumerates E f xs) (hg : Enumerates E g ys) :
    Enumerates E (branchArrow f g) (either xs ys) := by
  cases hf <;> cases hg <;> simp only [branchArrow, either, List.nil_append, List.append_nil]
  all_goals first | exact .any | exact .empty | exact .choices (by assumption) | skip
  rename_i left _ _ right
  apply Enumerates.choices
  intro k
  rw [Plan.fork_iff]
  simp only [ite_true, Bool.false_eq_true, ite_false, left, right,
    List.mem_append, or_and_right, exists_or]

private theorem enum_cross (hf : Enumerates E f xs) (hg : Enumerates E g ys) :
    Enumerates E (crossArrow f g) (together xs ys) := by
  have empty (zs : List (C × C)) : zs.flatMap (fun _ => ([] : List (C × C))) = [] := by
    induction zs with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  cases hf <;> cases hg <;> simp [crossArrow, together, empty]
  all_goals first | exact .any | exact .empty | exact .choices (by assumption) | skip
  rename_i left _ _ right
  apply Enumerates.choices
  intro k
  simp only [left, right]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨combine a b, List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩, h⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨a, ha, inner⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp inner
    exact ⟨a, ha, b, hb, h⟩

private theorem compileArrow_exact (t : T) :
    Enumerates E (compileArrow t) (gather t) := by
  induction t with
  | top => exact .any
  | arrow => exact .choices fun k => by simp
  | union _ _ left right => exact enum_branch left right
  | inter _ _ left right => exact enum_cross left right
  | base | bottom | pair | emptyRecord | record | variant => exact .empty

theorem chooseArrow_iff (t : T) (k : Option (C × C) → Plan C) :
    Plan.Holds E (chooseArrow t k) ↔ ∃ opt ∈ arrowOptions t, Plan.Holds E (k opt) := by
  have h := compileArrow_exact (E := E) t
  unfold chooseArrow arrowOptions
  generalize compileArrow t = f, gather t = xs at *
  cases h with
  | any | empty => simp
  | choices run =>
    rw [run]
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨some a, List.mem_map.mpr ⟨a, ha, rfl⟩, h⟩
    · rintro ⟨opt, mem, h⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
      exact ⟨a, ha, h⟩

/-! ## Size of the existing generator on proper arrow demands

This describes its delayed branching, without forcing the choices.
A leaf can still run an arbitrary test. -/

inductive ArrowCount : Ty d K → Nat → Prop where
  | arrow : ArrowCount (.arrow a r b s) 1
  | union : ArrowCount x m → ArrowCount y n → ArrowCount (.union x y) (m + n)
  | inter : ArrowCount x m → ArrowCount y n → ArrowCount (.inter x y) (m * n)

inductive Plan.Alternatives {α : Type} (leaf : Plan α → Prop) : Nat → Plan α → Prop where
  | one : leaf p → Alternatives leaf 1 p
  | fork {f : Bool → Plan α} : Alternatives leaf m (f true) →
      Alternatives leaf n (f false) → Alternatives leaf (m + n) (.fork f)

private theorem run_count {t : Ty d K} {n : Nat} (h : ArrowCount t n) :
    ∃ run, compileArrow t = .choices run ∧
      ∀ (leaf : Plan C → Prop) (l : Nat) (k : C × C → Plan C),
        (∀ x, Plan.Alternatives leaf l (k x)) → Plan.Alternatives leaf (n*l) (run k) := by
  induction h with
  | arrow =>
    refine ⟨_, rfl, fun leaf l k ok => ?_⟩
    rw [Nat.one_mul]
    exact ok _
  | union _ _ left right =>
    obtain ⟨f, hf, pf⟩ := left
    obtain ⟨g, hg, pg⟩ := right
    rw [compileArrow, hf, hg, branchArrow]
    refine ⟨_, rfl, fun leaf l k ok => ?_⟩
    rw [Nat.add_mul]
    exact .fork (pf leaf l k ok) (pg leaf l k ok)
  | inter _ _ left right =>
    obtain ⟨f, hf, pf⟩ := left
    obtain ⟨g, hg, pg⟩ := right
    rw [compileArrow, hf, hg, crossArrow]
    refine ⟨_, rfl, fun leaf l k ok => ?_⟩
    rw [Nat.mul_assoc]
    exact pf leaf _ _ fun a => pg leaf l _ fun b => ok (combine a b)

theorem ArrowCount.alternatives {t : Ty d K} {n : Nat} (h : ArrowCount t n)
    (leaf : Plan C → Prop) (k : Option (C × C) → Plan C) (ok : ∀ x, leaf (k (some x))) :
    Plan.Alternatives leaf n (chooseArrow t k) := by
  obtain ⟨run, eq, count⟩ := run_count h
  unfold chooseArrow
  rw [eq]
  simpa only [Nat.mul_one] using count leaf 1 (fun x => k (some x)) (fun x => .one (ok x))

end Yulang.Demand
