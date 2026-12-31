import Yulang.DemandResult

/-!
# Eliminating handler inputs

Two kinds of information can fix the intermediate computation. A
conditional least result of the action works even if a clause resumes.
In the other direction, the return and continuation demands determine
a finite choice of upper bounds on the action.
Both transformations preserve the signed effect obligations.
-/
namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "A" => RowInference.signedAlgebra d K
local notation "C" => Comp M

variable {s : Op → Signature (model d K) K}
  {Γ : List (Binding (model d K) Op K (Fin d))}
  {x y n : Expr Op K (Fin d)} {op : Op} {a b c : Comp (model d K)}

theorem narrow_return (le : Comp.le M a b)
    (h : Typing M V s (.mono (Comp.pure M b.1) :: Γ) y c) :
    Typing M V s (.mono (Comp.pure M a.1) :: Γ) y c := by
  rw [← infer_exact] at h ⊢
  exact narrow_close (b := Comp.pure M b.1) ⟨le.1, row_refl _⟩ h

/-- The continuation is covariant in the action result and latent row.
The operation payload in the innermost slot stays fixed. -/
theorem narrow_operation (le : Comp.le M a b)
    (h : Typing M V s (.mono (Comp.pure M (s op).input) ::
      .mono (Comp.pure M (Comp.arrow M (Comp.pure M (s op).output) b)) :: Γ) n c) :
    Typing M V s (.mono (Comp.pure M (s op).input) ::
      .mono (Comp.pure M (Comp.arrow M (Comp.pure M (s op).output) a)) :: Γ) n c := by
  rw [← infer_exact, ← sat_close] at h ⊢
  exact narrow_close (b := Comp.pure M (Comp.arrow M (Comp.pure M (s op).output) b))
    ⟨.arrow (.refl _) (row_refl _) le.1 le.2, row_refl _⟩ h

theorem residual_mono (keys : List K) {r t : Directed.Row d K} (le : RowLe r t) :
    RowLe ((A).residual keys r) ((A).residual keys t) := by
  intro o mem
  obtain ⟨inRow, kept⟩ := List.mem_filter.mp mem
  exact List.mem_filter.mpr ⟨le o inRow, kept⟩

theorem handler_principal (h : principal s x = some a) :
    Typing M V s Γ (.handler op x y n) c ↔
    Typing M V s Γ x a ∧
      Typing M V s (.mono (Comp.pure M a.1) :: Γ) y c ∧
      Typing M V s (.mono (Comp.pure M (s op).input) ::
        .mono (Comp.pure M (Comp.arrow M (Comp.pure M (s op).output) a)) :: Γ) n c ∧
      RowLe ((A).residual [(s op).key] a.2) c.2 := by
  rw [handler_iff]
  constructor
  · rintro ⟨input, tx, ty, tn, row⟩
    obtain ⟨ha, le⟩ := (principal_exact h Γ input).mp tx
    exact ⟨ha, narrow_return le ty, narrow_operation le tn,
      fun o mem => row o (residual_mono _ le.2 o mem)⟩
  · exact fun ok => ⟨a, ok⟩

/-- Only occurrences with zero weights can be removed. In particular
this upper bound does not admit an extra release debt on the same key. -/
theorem residual_iff (key : K) (r t : Directed.Row d K) :
    RowLe ((A).residual [key] r) t ↔ RowLe r (Directed.raw key :: t) := by
  constructor
  · intro le o mem
    by_cases cap : Directed.Capturable [key] o
    · have eq : o = Directed.raw key :=
        Directed.Occurrence.ext (List.mem_singleton.mp cap.1) cap.2
      exact List.mem_cons.mpr (.inl eq)
    · exact .tail _ (le o (List.mem_filter.mpr ⟨mem, by simp [cap]⟩))
  · intro le o mem
    obtain ⟨inRow, kept⟩ := List.mem_filter.mp mem
    rcases List.mem_cons.mp (le o inRow) with rfl | inTail
    · have cap : Directed.Capturable [key] (Directed.raw (n := d) key) :=
        ⟨.head _, fun _ => rfl⟩
      simp [cap] at kept
    · exact inTail

/-! ## Upper bounds induced by continuation uses

Each continuation has a known arrow head and a fixed, pure input.
Cut-free comparison with a target union must select one branch. A target
intersection constrains the same result twice. Consequently finite
branching suffices, including when a clause resumes more than once.
-/

open StructuralDecisions (Comparison)
local notation "T" => Ty d K

/-- Intersect row budgets by membership. Repeated occurrences are
harmless for the inclusion preorder. -/
private def commonRow (r t : Directed.Row d K) : Directed.Row d K :=
  r.filter (fun z => decide (z ∈ t))

def capResult (p q : C) : C :=
  (.inter p.1 q.1, commonRow p.2 q.2)

private theorem commonRow_mem {z : Directed.Occurrence d K} {r t : Directed.Row d K} :
    z ∈ commonRow r t ↔ z ∈ r ∧ z ∈ t := by simp [commonRow]

theorem le_capResult (p q r : C) :
    Comp.le M p (capResult q r) ↔ Comp.le M p q ∧ Comp.le M p r := by
  constructor
  · rintro ⟨ty, row⟩
    refine ⟨⟨.trans ty (.interLeft _ _), fun z hz => (commonRow_mem.mp (row z hz)).1⟩,
      .trans ty (.interRight _ _), fun z hz => ?_⟩
    exact (commonRow_mem.mp (row z hz)).2
  · rintro ⟨⟨t, h⟩, u, k⟩
    exact ⟨.interIntro t u, fun z hz =>
      commonRow_mem.mpr ⟨h z hz, k z hz⟩⟩

omit [DecidableEq K] in
private theorem rows_trans {r t u : Directed.Row d K} (h : RowLe r t) (k : RowLe t u) :
    RowLe r u := fun o mem => k o (h o mem)

omit [DecidableEq K] in
private theorem below {p q r : C} (h : Comp.le M p q) (k : Comp.le M q r) : Comp.le M p r :=
  ⟨.trans h.1 k.1, rows_trans h.2 k.2⟩

omit [DecidableEq K] in
private theorem resume_down {p q : C} {v t : T} (le : Comp.le M p q)
    (h : Subtype (Comp.arrow M (Comp.pure M v) q) t) :
    Subtype (Comp.arrow M (Comp.pure M v) p) t :=
  .trans (.arrow (.refl _) (row_refl _) le.1 le.2) h

omit [DecidableEq K] in
private theorem resume_union {p : C} {v u t : T}
    (h : Subtype (Comp.arrow M (Comp.pure M v) p) (.union u t)) :
    Subtype (Comp.arrow M (Comp.pure M v) p) u ∨
    Subtype (Comp.arrow M (Comp.pure M v) p) t := by
  change Subtype (.arrow v [] p.1 p.2) (.union u t) at h
  cases Comparison.complete (leRow := @RowLe d K) rows_trans h with
  | unionLeft le => exact .inl le.sound
  | unionRight le => exact .inr le.sound
  | record src => cases src

omit [DecidableEq K] in
private theorem resume_arrow {p : C} {v u t : T} {r e : Directed.Row d K}
    (h : Subtype (Comp.arrow M (Comp.pure M v) p) (.arrow u r t e)) :
    Comp.le M (u,r) (Comp.pure M v) ∧ Comp.le M p (t,e) := by
  change Subtype (.arrow v [] p.1 p.2) (.arrow u r t e) at h
  cases Comparison.complete (leRow := @RowLe d K) rows_trans h with
  | refl => exact ⟨⟨.refl _, row_refl _⟩, .refl _, row_refl _⟩
  | arrow arg argRow res resRow => exact ⟨⟨arg.sound, argRow⟩, res.sound, resRow⟩
  | record src => cases src

variable {B : Type}

/-- Lists can enumerate all options. A query can instead delay both
branches until a boolean selection is supplied. -/
structure InputChoice (B : Type) where
  fail : B
  either : (Unit → B) → (Unit → B) → B

/-- Propagate one continuation demand into the current action budget.
Only union targets ask for a boolean choice. -/
def restrictResume (choice : InputChoice B) (v : T) : T → C → (C → B) → B
  | .top, limit, k => k limit
  | .union u t, limit, k => choice.either (fun _ => restrictResume choice v u limit k)
      (fun _ => restrictResume choice v t limit k)
  | .inter u t, limit, k =>
    restrictResume choice v u limit (fun b => restrictResume choice v t b k)
  | .arrow u r t e, limit, k =>
    if checkComp (u,r) (Comp.pure M v) then k (capResult limit (t,e)) else choice.fail
  | _, _, _ => choice.fail

private theorem restrict_exact (choice : InputChoice B) (R : B → Prop)
    (no : ¬ R choice.fail) (splitOk : ∀ l r, R (choice.either l r) ↔ R (l ()) ∨ R (r ()))
    (v t : T) (limit : C) (k : C → B)
    (up : ∀ {p q}, R (k p) → Comp.le M p q → R (k q)) :
    R (restrictResume choice v t limit k) ↔
      ∃ p, Comp.le M p limit ∧ Subtype (Comp.arrow M (Comp.pure M v) p) t ∧ R (k p) := by
  induction t generalizing limit k with
  | top =>
    rw [restrictResume]
    exact ⟨fun h => ⟨limit, ⟨.refl _, row_refl _⟩, .top _, h⟩,
      fun ⟨_, le, _, hk⟩ => up hk le⟩
  | union u t iu it =>
    rw [restrictResume, splitOk, iu limit k up, it limit k up]
    constructor
    · rintro (⟨p, le, left, hk⟩ | ⟨p, le, right, hk⟩)
      · exact ⟨p, le, .trans left (.unionLeft _ _), hk⟩
      · exact ⟨p, le, .trans right (.unionRight _ _), hk⟩
    · rintro ⟨p, le, sub, hk⟩
      exact (resume_union sub).elim (fun l => .inl ⟨p, le, l, hk⟩)
        (fun r => .inr ⟨p, le, r, hk⟩)
  | inter u t iu it =>
    have next {p q : C} (hp : R (restrictResume choice v t p k)) (le : Comp.le M p q) :
        R (restrictResume choice v t q k) := by
      obtain ⟨r, hr, sub, hk⟩ := (it p k up).mp hp
      exact (it q k up).mpr ⟨r, below hr le, sub, hk⟩
    rw [restrictResume, iu limit _ next]
    constructor
    · rintro ⟨p, le, left, hp⟩
      obtain ⟨q, hq, right, hk⟩ := (it p k up).mp hp
      exact ⟨q, below hq le, .interIntro (resume_down hq left) right, hk⟩
    · rintro ⟨p, le, sub, hk⟩
      exact ⟨p, le, .trans sub (.interLeft _ _), (it p k up).mpr
        ⟨p, ⟨.refl _, row_refl _⟩, .trans sub (.interRight _ _), hk⟩⟩
  | arrow u r t e _ _ =>
    rw [restrictResume]
    constructor
    · intro h
      split at h
      · rename_i good
        obtain ⟨arg, ar⟩ := (checkComp_iff ..).mp good
        obtain ⟨le, res, rr⟩ := (le_capResult (capResult limit (t,e)) limit (t,e)).mp
          ⟨.refl _, row_refl _⟩
        exact ⟨_, le, .arrow arg ar res rr, h⟩
      · exact False.elim (no h)
    · rintro ⟨p, le, sub, hk⟩
      obtain ⟨arg, res⟩ := resume_arrow sub
      rw [ite_eq_left ((checkComp_iff ..).mpr arg)]
      exact up hk ((le_capResult ..).mpr ⟨le, res⟩)
  | _ =>
    simp only [restrictResume]
    refine ⟨fun h => False.elim (no h), ?_⟩
    rintro ⟨p, _, sub, _⟩
    change Subtype (.arrow v [] p.1 p.2) _ at sub
    cases Comparison.complete (leRow := @RowLe d K) rows_trans sub with
    | record src => cases src

private def restrictAll (choice : InputChoice B) (v : T) : List C → C → (C → B) → B
  | [], limit, k => k limit
  | t :: ts, limit, k =>
    restrictResume choice v t.1 limit (fun a => restrictAll choice v ts a k)

private theorem restrict_all_exact (choice : InputChoice B) (R : B → Prop)
    (no : ¬ R choice.fail) (splitOk : ∀ l r, R (choice.either l r) ↔ R (l ()) ∨ R (r ()))
    (v : T) (ts : List C) (limit : C) (k : C → B)
    (up : ∀ {p q}, R (k p) → Comp.le M p q → R (k q)) :
    R (restrictAll choice v ts limit k) ↔
      ∃ p, Comp.le M p limit ∧
        (∀ t ∈ ts, Subtype (Comp.arrow M (Comp.pure M v) p) t.1) ∧ R (k p) := by
  induction ts generalizing limit with
  | nil =>
    rw [restrictAll]
    exact ⟨fun h => ⟨limit, ⟨.refl _, row_refl _⟩, by simp, h⟩,
      fun ⟨_, le, _, hk⟩ => up hk le⟩
  | cons t ts ih =>
    have next {p q : C} (hp : R (restrictAll choice v ts p k)) (le : Comp.le M p q) :
        R (restrictAll choice v ts q k) := by
      obtain ⟨r, hr, sub, hk⟩ := (ih p).mp hp
      exact (ih q).mpr ⟨r, below hr le, sub, hk⟩
    erw [restrictAll, restrict_exact choice R no splitOk v t.1 limit (fun p => restrictAll choice v ts p k) next]
    constructor
    · rintro ⟨p, le, head, hp⟩
      obtain ⟨q, hq, tail, hk⟩ := (ih p).mp hp
      exact ⟨q, below hq le, List.forall_mem_cons.mpr ⟨resume_down hq head, tail⟩, hk⟩
    · rintro ⟨p, le, sub, hk⟩
      obtain ⟨head, tail⟩ := List.forall_mem_cons.mp sub
      exact ⟨p, le, head, (ih p).mpr ⟨p, ⟨.refl _, row_refl _⟩, tail, hk⟩⟩

/-- A fixed pair of successful traces gives two lists of local demands.
The operation payload is handled by the caller. -/
def foldInputs (choice : InputChoice B) (sig : Signature M K)
    (budget : Directed.Row d K) (returns resumes : List C) (k : C → B) : B :=
  restrictAll choice sig.output resumes
    (meet (returns.map Prod.fst), Directed.raw sig.key :: budget) k

theorem foldInputs_exact (choice : InputChoice B) (R : B → Prop)
    (no : ¬ R choice.fail) (splitOk : ∀ l r, R (choice.either l r) ↔ R (l ()) ∨ R (r ()))
    (sig : Signature M K) (budget : Directed.Row d K) (returns resumes : List C) (k : C → B)
    (up : ∀ {p q}, R (k p) → Comp.le M p q → R (k q)) :
    R (foldInputs choice sig budget returns resumes k) ↔
    ∃ i, R (k i) ∧
      (∀ t ∈ returns, Comp.le M (Comp.pure M i.1) t) ∧
      (∀ t ∈ resumes, Comp.le M (Comp.pure M (Comp.arrow M (Comp.pure M sig.output) i)) t) ∧
      RowLe ((A).residual [sig.key] i.2) budget := by
  erw [foldInputs, restrict_all_exact choice R no splitOk sig.output resumes _ k up]
  constructor
  · rintro ⟨i, ⟨val, row⟩, sub, ok⟩
    exact ⟨i, ok, fun t mem => ⟨(le_meet ..).mp val t.1 (List.mem_map_of_mem mem), row_bottom _⟩,
      fun t mem => ⟨sub t mem, row_bottom _⟩, (residual_iff ..).mpr row⟩
  · rintro ⟨i, ok, ret, res, row⟩
    refine ⟨i, ⟨(le_meet ..).mpr ?_, (residual_iff ..).mp row⟩, fun t h => (res t h).1, ok⟩
    intro t mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    exact (ret p hp).1

end Yulang.Demand
