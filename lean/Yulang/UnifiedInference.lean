import Yulang.InfiniteOperationalCorrespondence
import Yulang.StructuralDecisions
import Yulang.StructuralRowResolution
import Yulang.RoleDictionaries
import Yulang.Methods

/-!
One entry for the resolved core in §8 of the unified inference design.
The code of a binding is evaluated once, including when the static
environment admits different instances of its result. The constraints
and runtime use the existing signed shallow-handler semantics.
-/

namespace Yulang.UnifiedInference

open Directed OperationalTyping InfiniteOperationalCorrespondence
open OperationalCorrespondence (erase signatureTerms)
open Inference (Comp CompTerm TyTerm RowTerm extend extend_none extend_some fresh₀ fresh₁ lift₂)
open RecursiveEffects (SchemeEnv Scheme Formula generate BindingTyping)

variable {n : Nat} {Key Atom α : Type}

/-- A flag records whether a parameter binds without starting a
computation. The last argument always enters the body. -/
def valuePrefix : List Bool → Nat
  | true :: y :: ys => 1 + valuePrefix (y :: ys)
  | _ => 0

/-- Metadata from the resolved declaration at each head. Application
preserves the independent declaration of a partial used as its argument. -/
inductive Stages where
  | head (flags : List Bool)
  | apply (function argument : Stages)

-- Some 0 means a value that cannot bind another argument without a
-- computation. None is a computation, including a saturated call.
private def remaining : RecursiveEffects.Expr Key Key (Fin n) → Stages → Option Nat
  | .app f x, .apply hf hx => do
      let .succ rest ← remaining f hf | none
      let _ ← remaining x hx
      return rest
  | .var _, .head stages | .lam _, .head stages => some (valuePrefix stages)
  | e, _ => if e.isValue then some 0 else none

def nonexpansive (stages : Stages) (e : RecursiveEffects.Expr Key Key (Fin n)) : Bool :=
  (remaining e stages).isSome

inductive Block (n : Nat) (Key Atom : Type) : List Shape → Shape → Type where
  | last : Expr n Key Atom Γ s → Block n Key Atom Γ s
  | bind : Stages → Expr n Key Atom Γ a → Block n Key Atom (a :: Γ) s → Block n Key Atom Γ s

variable {Γ : List Shape} {s : Shape}

def code {Γ : List Shape} : Block n Key Atom Γ s → Expr n Key Atom Γ s
  | .last term => term
  | .bind _ rhs body => .letE rhs (code body)

private def template (ctx : SchemeEnv Key (Fin n) α)
    (rhs : RecursiveEffects.Expr Key Key (Fin n)) : Scheme Key (Fin n) α :=
  .and (generate (signatureTerms Key (Option α)) ctx.lift rhs (CompTerm.pure (.var none)))
    (.rowLe .empty (.var none))

/-- All uses of a monomorphic binding refer to the first existential slot.
A value template instead quantifies a local slot at each lookup. -/
def constraints {Γ : List Shape} {α : Type} (ctx : SchemeEnv Key (Fin n) α) :
    Block n Key Atom Γ s → CompTerm α → Formula Key (Fin n) α
  | .last term, out => generate (signatureTerms Key α) ctx (erase term) out
  | .bind stages rhs body, out =>
    let e := erase rhs
    if nonexpansive stages e then
      .and (.existsSlot (generate (signatureTerms Key (Option α)) ctx.lift e
        (CompTerm.pure (.var none)))) (constraints (template ctx e :: ctx) body out)
    else
      let outer := RecursiveEffects.env₂ ctx
      .existsSlot (.existsSlot (.and
        (generate (signatureTerms Key (Option (Option α))) outer e fresh₀)
        (.and (constraints (Scheme.mono (CompTerm.pure fresh₀.ty) :: outer) body fresh₁)
          (Formula.compLe ⟨fresh₁.ty, .join fresh₀.row fresh₁.row⟩ (lift₂ out)))))

/-! Eliminate one existential computation by propagating the joint
lower bound to its upper requirements. All plans operate on the same
formulas and signed sets as the generator and the safety theorem. -/
namespace Projection

open RecursiveRows (algebra)
open RowInference (RowExpr rowEnv fromCoreRow)
open InfiniteRowHygiene (Included)

private abbrev F (n : Nat) (Key α : Type) := Formula Key (Fin n) α
private abbrev R (n : Nat) (Key α : Type) := RowExpr Key (Fin n) α
private abbrev Holds (ρ : α → CoreComp n Key) (p : F n Key α) :=
  p.Holds (Model n Key) (rowView n Key) ρ
private abbrev Le (a b : CoreComp n Key) := Comp.le (Model n Key) a b

private structure Bound (n : Nat) (Key α : Type) where
  ty : TyTerm α := .bottom
  row : R n Key α := .empty

private def Bound.eval (ρ : α → CoreComp n Key) (d : Bound n Key α) : CoreComp n Key :=
  (d.ty.eval (Model n Key) ρ, d.row.eval (algebra n Key) (rowEnv (rowView n Key) ρ))

private abbrev bindSlot (ρ : α → CoreComp n Key) (x : CoreComp n Key) :=
  extend (m := Model n Key) ρ x

private structure Plan (p : F n Key (Option α)) where
  lower : Bound n Key α
  check : Bound n Key α → F n Key α
  forward : ∀ (ρ : α → CoreComp n Key) x, Holds (bindSlot ρ x) p →
    Le (lower.eval ρ) x ∧ ∀ d, Le (d.eval ρ) x → Holds ρ (check d)
  backward : ∀ (ρ : α → CoreComp n Key) d, Le (lower.eval ρ) (d.eval ρ) →
    Holds ρ (check d) → Holds (bindSlot ρ (d.eval ρ)) p

private def unionTy : TyTerm α → TyTerm α → TyTerm α
  | .bottom, b => b
  | a, .bottom => a
  | a, b => .union a b

private def unionRow : R n Key α → R n Key α → R n Key α
  | .empty, b => b
  | a, .empty => a
  | a, b => .union a b

private def Bound.join (a b : Bound n Key α) : Bound n Key α :=
  ⟨unionTy a.ty b.ty, unionRow a.row b.row⟩

private theorem unionTy_exact (a b : TyTerm α) (ρ : α → CoreComp n Key) (x : CoreType n Key) :
    (Model n Key).subTy ((unionTy a b).eval (Model n Key) ρ) x ↔
    (Model n Key).subTy (a.eval (Model n Key) ρ) x ∧
    (Model n Key).subTy (b.eval (Model n Key) ρ) x := by
  unfold unionTy
  split
  · exact ⟨fun h => ⟨.bottom _, h⟩, And.right⟩
  · exact ⟨fun h => ⟨h, .bottom _⟩, And.left⟩
  · exact ⟨fun h => ⟨.trans (.unionLeft _ _) h, .trans (.unionRight _ _) h⟩,
      fun h => .unionElim h.1 h.2⟩

private theorem unionRow_exact (a b : R n Key α) (ρ : α → CoreComp n Key)
    (x : RecursiveRows.SetRow n Key) :
    let env := rowEnv (rowView n Key) ρ
    Included ((unionRow a b).eval (algebra n Key) env) x ↔
    Included (a.eval (algebra n Key) env) x ∧ Included (b.eval (algebra n Key) env) x := by
  unfold unionRow
  split
  · exact ⟨fun h => ⟨fun _ m => m.elim, h⟩, And.right⟩
  · exact ⟨fun h => ⟨h, fun _ m => m.elim⟩, And.left⟩
  · exact ⟨fun h => ⟨fun k m => h k (.inl m), fun k m => h k (.inr m)⟩,
      fun h k m => m.elim (h.1 k) (h.2 k)⟩

private theorem Bound.join_exact (a b : Bound n Key α) (ρ : α → CoreComp n Key)
    (x : CoreComp n Key) :
    Le ((a.join b).eval ρ) x ↔ Le (a.eval ρ) x ∧ Le (b.eval ρ) x := by
  have types := unionTy_exact a.ty b.ty ρ x.1
  have eff := unionRow_exact a.row b.row ρ x.2
  exact ⟨fun h => ⟨⟨(types.mp h.1).1, (eff.mp h.2).1⟩, ⟨(types.mp h.1).2, (eff.mp h.2).2⟩⟩,
    fun h => ⟨types.mpr ⟨h.1.1, h.2.1⟩, eff.mpr ⟨h.1.2, h.2.2⟩⟩⟩

private def both : F n Key α → F n Key α → F n Key α
  | .bot, _ | _, .bot => .bot
  | .top, b => b
  | a, .top => a
  | a, b => .and a b

private theorem both_exact (a b : F n Key α) (ρ : α → CoreComp n Key) :
    Holds ρ (both a b) ↔ Holds ρ a ∧ Holds ρ b := by
  unfold both
  split
  · exact ⟨False.elim, And.left⟩
  · exact ⟨False.elim, And.right⟩
  · exact ⟨fun h => ⟨trivial, h⟩, And.right⟩
  · exact ⟨fun h => ⟨h, trivial⟩, And.left⟩
  · rfl

private def Plan.join {p q : F n Key (Option α)} (a : Plan p) (b : Plan q) :
    Plan (.and p q) where
  lower := a.lower.join b.lower
  check d := both (a.check d) (b.check d)
  forward ρ x h := by
    obtain ⟨ha, ea⟩ := a.forward ρ x h.1
    obtain ⟨hb, eb⟩ := b.forward ρ x h.2
    exact ⟨(Bound.join_exact _ _ ρ x).mpr ⟨ha, hb⟩,
      fun d hd => (both_exact _ _ ρ).mpr ⟨ea d hd, eb d hd⟩⟩
  backward ρ d h e := by
    obtain ⟨ha, hb⟩ := (Bound.join_exact _ _ ρ _).mp h
    obtain ⟨ea, eb⟩ := (both_exact _ _ ρ).mp e
    exact ⟨a.backward ρ d ha ea, b.backward ρ d hb eb⟩

private def Plan.close {p : F n Key (Option α)} (a : Plan p) : F n Key α :=
  a.check a.lower

private theorem Plan.exact {p : F n Key (Option α)} (a : Plan p) (ρ : α → CoreComp n Key) :
    Holds ρ a.close ↔ Holds ρ (.existsSlot p) := by
  constructor
  · exact fun h => ⟨_, a.backward ρ a.lower ⟨.refl _, fun _ m => m⟩ h⟩
  · rintro ⟨x, h⟩
    obtain ⟨lo, check⟩ := a.forward ρ x h
    exact check a.lower lo

private def independent : R n Key (Option α) → Bool
  | .var x => x.isSome
  | .union a b => independent a && independent b
  | .protect _ _ r | .release _ _ r | .residual _ r => independent r
  | .head _ | .empty => true

private def fill (d : R n Key α) (r : R n Key (Option α)) : R n Key α :=
  r.subst fun | none => d | some i => .var i

private abbrev rows (ρ : α → CoreComp n Key) := rowEnv (rowView n Key) ρ

private theorem fill_eval (r : R n Key (Option α)) (ρ : α → CoreComp n Key)
    (d : Bound n Key α) :
    (fill d.row r).eval (algebra n Key) (rows ρ) =
      r.eval (algebra n Key) (rows (bindSlot ρ (d.eval ρ))) := by
  rw [fill, RowExpr.eval_subst]
  congr 1
  funext i
  cases i <;> rfl

private theorem independent_eval (r : R n Key (Option α)) (h : independent r)
    (ρ : α → CoreComp n Key) (x : CoreComp n Key) :
    (fill .empty r).eval (algebra n Key) (rows ρ) =
      r.eval (algebra n Key) (rows (bindSlot ρ x)) := by
  unfold fill
  induction r with
  | var i => cases i <;> simp_all [independent]; rfl
  | _ => simp_all only [independent, Bool.and_eq_true, RowExpr.subst, RowExpr.eval]

private def closed : R n Key α → Bool
  | .var _ => false
  | .union a b => closed a && closed b
  | .protect _ _ r | .release _ _ r | .residual _ r => closed r
  | .head _ | .empty => true

-- Subtract just the occurrences of a closed sibling that survive
-- all its enclosing residuals. The incoming row may itself be infinite.
private def subtract [DecidableEq Key] (skip : Occurrence n Key → Bool) (l : R n Key α) :
    R n Key β → R n Key α
  | .empty | .var _ => l
  | .head k => if skip (raw k) then l else .residual [k] l
  | .union a b => subtract skip (subtract skip l a) b
  | .protect i p r => .protect i p (subtract (skip ∘ protect i p) (.release i p l) r)
  | .release i p r => .release i p (subtract (skip ∘ release i p) (.protect i p l) r)
  | .residual ks r => subtract (fun o => skip o || decide (Capturable ks o)) l r

private theorem capture_one (k : Key) (o : Occurrence n Key) :
    Capturable [k] o ↔ o = raw k := by
  constructor
  · rintro ⟨h, w⟩
    exact Occurrence.ext (List.mem_singleton.mp h) w
  · rintro rfl
    exact ⟨List.mem_singleton_self _, fun _ => rfl⟩

private theorem protectAt (i : Fin n) (p : Permission Key) (row : RecursiveRows.SetRow n Key)
    (o : Occurrence n Key) :
    (algebra n Key).protect i p row (protect i p o) ↔ row o :=
  InfiniteRowHygiene.image_apply_iff _ (InfiniteRowHygiene.protect_injective i p) row o

private theorem releaseAt (i : Fin n) (p : Permission Key) (row : RecursiveRows.SetRow n Key)
    (o : Occurrence n Key) :
    (algebra n Key).release i p row (release i p o) ↔ row o :=
  InfiniteRowHygiene.image_apply_iff _ (InfiniteRowHygiene.release_injective i p) row o

private theorem subtract_exact [DecidableEq Key] (ρ : α → CoreComp n Key) (σ : β → CoreComp n Key)
    (skip : Occurrence n Key → Bool) (l : R n Key α) (r : R n Key β) (h : closed r)
    (o : Occurrence n Key) :
    (subtract skip l r).eval (algebra n Key) (rows ρ) o ↔
      l.eval (algebra n Key) (rows ρ) o ∧ (r.eval (algebra n Key) (rows σ) o → skip o) := by
  induction r generalizing l skip o with
  | empty => exact ⟨fun m => ⟨m, False.elim⟩, And.left⟩
  | var => contradiction
  | head k =>
    simp only [subtract]
    split
    · rename_i yes
      exact ⟨fun m => ⟨m, fun e => e.symm ▸ yes⟩, And.left⟩
    · rename_i no
      exact ⟨fun m => ⟨m.1, fun e => False.elim (m.2 ((capture_one _ _).mpr e))⟩,
        fun m => ⟨m.1, fun c => no (by
          have eq := (capture_one _ _).mp c
          exact eq ▸ m.2 eq)⟩⟩
  | union a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [subtract, ib _ _ hb, ia _ _ ha]
    exact ⟨fun m => ⟨m.1.1, fun e => e.elim m.1.2 m.2⟩,
      fun m => ⟨⟨m.1, fun e => m.2 (.inl e)⟩, fun e => m.2 (.inr e)⟩⟩
  | residual ks r ih =>
    rw [subtract, ih _ _ h]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    refine and_congr_right fun _ => ⟨fun m e => (m e.1).resolve_right e.2, fun m e => ?_⟩
    by_cases c : Capturable ks o
    · exact .inr c
    · exact .inl (m ⟨e, c⟩)
  | protect i p r ih =>
    rw [← protect_release i p o, subtract, RowExpr.eval, RowExpr.eval]
    erw [protectAt i p, protectAt i p, ih _ _ h, RowExpr.eval, releaseAt i p]
    simp only [Function.comp_apply, protect_release]
  | release i p r ih =>
    rw [← release_protect i p o, subtract, RowExpr.eval, RowExpr.eval]
    erw [releaseAt i p, releaseAt i p, ih _ _ h, RowExpr.eval, protectAt i p]
    simp only [Function.comp_apply, release_protect]

-- Compute the least required row and the part no slot assignment can supply.
private structure Pull (l : R n Key α) (r : R n Key (Option α)) where
  need : R n Key α
  guard : F n Key α
  exact : ∀ ρ x, Included (l.eval (algebra n Key) (rows ρ))
      (r.eval (algebra n Key) (rows (bindSlot ρ x))) ↔
    Included (need.eval (algebra n Key) (rows ρ)) x.2 ∧ Holds ρ guard

private def occurrences [DecidableEq Key] (r : R n Key α) : Row n Key :=
  r.eval (RowInference.signedAlgebra n Key) (fun _ => [])

private theorem closed_exact [DecidableEq Key] (r : R n Key α) (fixed : closed r) (ρ : α → CoreComp n Key)
    (k : Occurrence n Key) :
    r.eval (algebra n Key) (rows ρ) k ↔ k ∈ occurrences r := by
  have same : r.eval (algebra n Key) (rows ρ) =
      r.eval (algebra n Key) (fun _ => RecursiveRows.ofList []) := by
    induction r <;> simp_all only [closed, Bool.and_eq_true, RowExpr.eval, Bool.false_eq_true]
  rw [same]
  exact RecursiveRows.finite_eval r (fun _ => []) k

private theorem minus_union [DecidableEq Key] (l : R n Key α) (a b : R n Key (Option α))
    (ha : closed a) (ρ : α → CoreComp n Key) (σ : Option α → CoreComp n Key) :
    Included (l.eval (algebra n Key) (rows ρ)) ((RowExpr.union a b).eval (algebra n Key) (rows σ)) ↔
      Included ((subtract (fun _ => false) l a).eval (algebra n Key) (rows ρ))
        (b.eval (algebra n Key) (rows σ)) := by
  constructor
  · intro inc o m
    obtain ⟨member, skip⟩ := (subtract_exact ρ σ _ l a ha o).mp m
    exact (inc o member).resolve_left (fun h => Bool.false_ne_true (skip h))
  · intro inc o m
    by_cases e : o ∈ occurrences a
    · exact .inl ((closed_exact a ha σ o).mpr e)
    · exact .inr (inc o ((subtract_exact ρ σ _ l a ha o).mpr
        ⟨m, fun h => False.elim (e ((closed_exact a ha σ o).mp h))⟩))

private def pull [DecidableEq Key] (l : R n Key α) :
    (r : R n Key (Option α)) → Option (Pull l r)
  | .var none => some ⟨l, .top, fun _ _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩⟩
  | .protect i p r => do
    let u ← pull (.release i p l) r
    return ⟨u.need, u.guard, fun ρ x => Iff.trans (by
      constructor
      · rintro inc o ⟨t, m, rfl⟩
        obtain ⟨v, mv, eq⟩ := inc t m
        simpa only [← eq, release_protect] using mv
      · intro inc o m
        exact ⟨_, inc _ ⟨o, m, rfl⟩, protect_release i p o⟩) (u.exact ρ x)⟩
  | .release i p r => do
    let u ← pull (.protect i p l) r
    return ⟨u.need, u.guard, fun ρ x => Iff.trans (by
      constructor
      · rintro inc o ⟨t, m, rfl⟩
        obtain ⟨v, mv, eq⟩ := inc t m
        simpa only [← eq, protect_release] using mv
      · intro inc o m
        exact ⟨_, inc _ ⟨o, m, rfl⟩, release_protect i p o⟩) (u.exact ρ x)⟩
  | .residual ks r => do
    let u ← pull l r
    return ⟨u.need, both u.guard (.effectLe l (.residual ks l)), fun ρ x => by
      rw [both_exact]
      constructor
      · intro inc
        obtain ⟨lo, guard⟩ := (u.exact ρ x).mp (fun o m => (inc o m).1)
        exact ⟨lo, guard, fun o m => ⟨m, (inc o m).2⟩⟩
      · rintro ⟨lo, guard, rest⟩ o m
        exact ⟨(u.exact ρ x).mpr ⟨lo, guard⟩ o m, (rest o m).2⟩⟩
  | .union a b =>
    if ha : closed a then do
      let u ← pull (subtract (fun _ => false) l a) b
      return ⟨u.need, u.guard, fun ρ x =>
        (minus_union l a b ha ρ (bindSlot ρ x)).trans (u.exact ρ x)⟩
    else if hb : closed b then do
      let u ← pull (subtract (fun _ => false) l b) a
      return ⟨u.need, u.guard, fun ρ x =>
        Iff.trans ⟨fun h o m => (h o m).symm, fun h o m => (h o m).symm⟩
          ((minus_union l b a hb ρ (bindSlot ρ x)).trans (u.exact ρ x))⟩
    else none
  | _ => none
termination_by structural r => r

private def lowerRow (l r : R n Key (Option α)) (h : independent l)
    (u : Pull (fill .empty l) r) : Plan (.effectLe l r) where
  lower := { row := u.need }
  check _ := u.guard
  forward ρ x e := by
    have eq := u.exact ρ x
    rw [independent_eval l h ρ x] at eq
    obtain ⟨lo, check⟩ := eq.mp e
    exact ⟨⟨.bottom _, lo⟩, fun _ _ => check⟩
  backward ρ d bound guard := by
    have eq := u.exact ρ (d.eval ρ)
    rw [independent_eval l h ρ (d.eval ρ)] at eq
    exact eq.mpr ⟨bound.2, guard⟩

private def upperRow (l r : R n Key (Option α)) (h : independent r) :
    Plan (.effectLe l r) where
  lower := {}
  check d := .effectLe (fill d.row l) (fill .empty r)
  forward ρ x e := by
    refine ⟨⟨.bottom _, fun _ h => h.elim⟩, ?_⟩
    intro d smaller
    change Included ((fill d.row l).eval (algebra n Key) (rows ρ))
      ((fill .empty r).eval (algebra n Key) (rows ρ))
    rw [fill_eval l ρ d, independent_eval r h ρ x]
    apply fun k m => e k (RecursiveRows.eval_mono l _ _ ?_ k m)
    intro i
    cases i with
    | none => exact smaller.2
    | some => exact fun _ m => m
  backward ρ d _ e := by
    change Included ((fill d.row l).eval (algebra n Key) (rows ρ))
      ((fill .empty r).eval (algebra n Key) (rows ρ)) at e
    rw [fill_eval l ρ d, independent_eval r h ρ (d.eval ρ)] at e
    exact e

private def belowSlot : R n Key (Option α) → Bool
  | .empty | .var none => true
  | .residual _ a => belowSlot a
  | _ => false

private theorem belowSlot_exact (r : R n Key (Option α)) (h : belowSlot r)
    (ρ : α → CoreComp n Key) (x : CoreComp n Key) :
    Included (r.eval (algebra n Key) (rows (bindSlot ρ x))) x.2 := by
  induction r with
  | empty => exact fun _ e => e.elim
  | var i => cases i with
    | none => exact fun _ e => e
    | some => contradiction
  | residual _ _ ih => exact fun o e => ih h o e.1
  | _ => contradiction

private def redundantRow (l : R n Key (Option α)) (h : belowSlot l) :
    Plan (.effectLe l (.var none)) where
  lower := {}
  check _ := .top
  forward _ _ _ := ⟨⟨.bottom _, fun _ m => m.elim⟩, fun _ _ => trivial⟩
  backward ρ d _ _ := belowSlot_exact l h ρ (d.eval ρ)

private def splitRow {a b r : R n Key (Option α)} (p : Plan (.effectLe a r))
    (q : Plan (.effectLe b r)) : Plan (.effectLe (.union a b) r) where
  lower := (p.join q).lower
  check := (p.join q).check
  forward ρ x h := (p.join q).forward ρ x
    ⟨fun o m => h o (.inl m), fun o m => h o (.inr m)⟩
  backward ρ d hd e := by
    have h := (p.join q).backward ρ d hd e
    exact fun o m => m.elim (h.1 o) (h.2 o)

private def rowPlan [DecidableEq Key] (l r : R n Key (Option α)) :
    Option (Plan (.effectLe l r)) :=
  if h : independent r then some (upperRow l r h)
  else if h : independent l then (pull (fill .empty l) r).map (lowerRow l r h)
  else match l with
    | .union a b => do
      let p ← rowPlan a r
      let q ← rowPlan b r
      return splitRow p q
    | source => match r with
      | .var none => if h : belowSlot source then some (redundantRow source h) else none
      | _ => none
termination_by structural l

private def outerRow : RowTerm (Option α) → Bool
  | .empty => true
  | .var i => i.isSome
  | .join a b => outerRow a && outerRow b

private def outer : TyTerm (Option α) → Bool
  | .base _ | .top | .bottom | .emptyRecord => true
  | .var i => i.isSome
  | .union a b | .inter a b | .pair a b | .record _ a b => outer a && outer b
  | .variant _ a => outer a
  | .arrow a r b s => outer a && outerRow r && outer b && outerRow s

private def dropSlot : Option α → CompTerm α
  | none => .pure .bottom
  | some i => .var i

private theorem outerRow_eval (r : RowTerm (Option α)) (h : outerRow r)
    (ρ : α → CoreComp n Key) (x : CoreComp n Key) :
    (r.subst dropSlot).eval (Model n Key) ρ = r.eval (Model n Key) (bindSlot ρ x) := by
  induction r with
  | var i => cases i <;> simp_all [outerRow]; rfl
  | _ => simp_all only [outerRow, Bool.and_eq_true, RowTerm.subst, RowTerm.eval]

private theorem outer_eval (t : TyTerm (Option α)) (h : outer t)
    (ρ : α → CoreComp n Key) (x : CoreComp n Key) :
    (t.subst dropSlot).eval (Model n Key) ρ = t.eval (Model n Key) (bindSlot ρ x) := by
  induction t with
  | var i => cases i <;> simp_all [outer]; rfl
  | arrow a r b s ia ib =>
    simp only [outer, Bool.and_eq_true] at h
    simp only [TyTerm.subst, TyTerm.eval, ia h.1.1.1, ib h.1.2,
      outerRow_eval r h.1.1.2 ρ x, outerRow_eval s h.2 ρ x]
  | _ => simp_all only [outer, Bool.and_eq_true, TyTerm.subst, TyTerm.eval]

private def lowerTy (t : TyTerm (Option α)) (h : outer t) :
    Plan (n := n) (Key := Key) (.tyLe t (.var none)) where
  lower := { ty := t.subst dropSlot }
  check _ := .top
  forward ρ x e := by
    refine ⟨⟨?_, fun _ m => m.elim⟩, fun _ _ => trivial⟩
    change (Model n Key).subTy ((t.subst dropSlot).eval (Model n Key) ρ) x.1
    rw [outer_eval t h ρ x]
    exact e
  backward ρ d bound _ := by
    change (Model n Key).subTy (t.eval (Model n Key) (bindSlot ρ (d.eval ρ))) (d.eval ρ).1
    rw [← outer_eval t h]
    exact bound.1

-- Invert outer constructors even when the subtyping derivation
-- passes through an intermediate union or intersection.
private def accepts (source : CoreType n Key) : CoreType n Key → Prop
  | .top => True
  | .union a b => accepts source a ∨ accepts source b
  | .inter a b => accepts source a ∧ accepts source b
  | .pair a b => match source with
    | .pair x y => StructuralBase.Subtype Included x a ∧ StructuralBase.Subtype Included y b
    | _ => False
  | .arrow a r b s => match source with
    | .arrow x p y q =>
      Le (a, r) (x, p) ∧ Le (y, q) (b, s)
    | _ => False
  | _ => False

private theorem accepts_mono (source : CoreType n Key) {a b : CoreType n Key}
    (sub : StructuralBase.Subtype Included a b) : accepts source a → accepts source b := by
  induction sub with
  | refl => exact id
  | trans _ _ i j => exact j ∘ i
  | bottom => exact False.elim
  | top => exact fun _ => trivial
  | unionLeft => exact Or.inl
  | unionRight => exact Or.inr
  | unionElim _ _ i j => exact fun h => h.elim i j
  | interLeft => exact And.left
  | interRight => exact And.right
  | interIntro _ _ i j => exact fun h => ⟨i h, j h⟩
  | pair a b _ _ =>
    cases source <;> simp only [accepts] <;> try exact False.elim
    exact fun h => ⟨.trans h.1 a, .trans h.2 b⟩
  | arrow a r b s _ _ =>
    cases source <;> simp only [accepts] <;> try exact False.elim
    exact fun h => ⟨⟨.trans a h.1.1, fun k m => h.1.2 k (r k m)⟩,
      ⟨.trans h.2.1 b, fun k m => s k (h.2.2 k m)⟩⟩
  | variant => exact False.elim
  | record shape _ _ _ _ => cases shape <;> exact False.elim

private def compareTy : TyTerm α → TyTerm α → F n Key α
  | .bottom, _ | _, .top => .top
  | .union a b, y => both (compareTy a y) (compareTy b y)
  | x, .inter a b => both (compareTy x a) (compareTy x b)
  | .pair x y, .pair a b => both (compareTy x a) (compareTy y b)
  | .arrow x p y q, .arrow a r b s =>
    both (both (compareTy a x) (.rowLe r p)) (both (compareTy y b) (.rowLe q s))
  | .base a, .base b => if a = b then .top else .bot
  | a, b => .tyLe a b
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals simp_wf <;> omega

private theorem compareTy_exact (ρ : α → CoreComp n Key) (a b : TyTerm α) :
    Holds ρ (compareTy a b) ↔ Holds ρ (.tyLe a b) := by
  fun_induction compareTy a b with
  | case1 => exact ⟨fun _ => .bottom _, fun _ => trivial⟩
  | case2 => exact ⟨fun _ => .top _, fun _ => trivial⟩
  | case3 _ _ _ _ ix iy =>
    refine (both_exact _ _ ρ).trans ((and_congr ix iy).trans ?_)
    exact StructuralBase.union_is_join _ _ _ |>.symm
  | case4 _ _ _ _ _ ix iy =>
    refine (both_exact _ _ ρ).trans ((and_congr ix iy).trans ?_)
    exact StructuralBase.inter_is_meet _ _ _ |>.symm
  | case5 x y _ _ ix iy =>
    refine (both_exact _ _ ρ).trans ((and_congr ix iy).trans ?_)
    refine ⟨fun h => .pair h.1 h.2, fun h => ?_⟩
    exact accepts_mono (.pair (x.eval (Model n Key) ρ) (y.eval (Model n Key) ρ)) h ⟨.refl _, .refl _⟩
  | case6 x p y q _ _ _ _ ix iy =>
    refine (both_exact _ _ ρ).trans ?_
    refine ((and_congr ((both_exact _ _ ρ).trans (and_congr ix Iff.rfl))
      ((both_exact _ _ ρ).trans (and_congr iy Iff.rfl)))).trans ?_
    refine ⟨fun h => .arrow h.1.1 h.1.2 h.2.1 h.2.2, fun h => ?_⟩
    exact accepts_mono ((TyTerm.arrow x p y q).eval (Model n Key) ρ) h
      ⟨⟨.refl _, fun _ m => m⟩, ⟨.refl _, fun _ m => m⟩⟩
  | case7 => exact ⟨fun _ => .refl _, fun _ => trivial⟩
  | case8 _ _ different =>
    exact ⟨False.elim, StructuralBase.distinct_bases_not_subtypes different⟩
  | case9 => rfl

private def upperTy (t : TyTerm (Option α)) (h : outer t) :
    Plan (n := n) (Key := Key) (.tyLe (.var none) t) where
  lower := {}
  check d := compareTy d.ty (t.subst dropSlot)
  forward ρ x e := by
    refine ⟨⟨.bottom _, fun _ m => m.elim⟩, ?_⟩
    intro d smaller
    apply (compareTy_exact ρ _ _).mpr
    simp only [Holds, Formula.Holds, outer_eval t h ρ x]
    exact StructuralBase.Subtype.trans smaller.1 e
  backward ρ d _ e := by
    have e := (compareTy_exact ρ _ _).mp e
    simp only [Holds, Formula.Holds, outer_eval t h ρ (d.eval ρ)] at e
    exact e

private def outsideTy (a b : TyTerm (Option α)) (ha : outer a) (hb : outer b) :
    Plan (n := n) (Key := Key) (.tyLe a b) where
  lower := {}
  check _ := .tyLe (a.subst dropSlot) (b.subst dropSlot)
  forward ρ x e := by
    refine ⟨⟨.bottom _, fun _ m => m.elim⟩, fun _ _ => ?_⟩
    simp only [Holds, Formula.Holds, outer_eval a ha ρ x, outer_eval b hb ρ x]
    exact e
  backward ρ d _ e := by
    simp only [Holds, Formula.Holds, outer_eval a ha ρ (d.eval ρ),
      outer_eval b hb ρ (d.eval ρ)] at e
    exact e

private theorem coreRow_exact (a b : RowTerm α) (ρ : α → CoreComp n Key) :
    Holds ρ (.effectLe (fromCoreRow a) (fromCoreRow b)) ↔ Holds ρ (.rowLe a b) := by
  simp only [Holds, Formula.Holds]
  rw [RowInference.eval_fromCoreRow (rowView n Key) ρ a,
    RowInference.eval_fromCoreRow (rowView n Key) ρ b]
  rfl

private def coreRowPlan [DecidableEq Key] (a b : RowTerm (Option α)) :
    Option (Plan (n := n) (Key := Key) (.rowLe a b)) := do
  let plan ← rowPlan (n := n) (Key := Key) (fromCoreRow a) (fromCoreRow b)
  return {
    lower := plan.lower
    check := plan.check
    forward := fun ρ x e => plan.forward ρ x ((coreRow_exact a b _).mpr e)
    backward := fun ρ d h e => (coreRow_exact a b _).mp (plan.backward ρ d h e)
  }

private def atomPlan [DecidableEq Key] : (p : F n Key (Option α)) → Option (Plan p)
  | .tyLe a b =>
    if ha : outer a then
      if hb : outer b then some (outsideTy a b ha hb)
      else match b with
        | .var none => some (lowerTy a ha)
        | _ => none
    else match a with
      | .var none =>
        if hb : outer b then some (upperTy b hb)
        else match b with
          | .var none => some {
              lower := {}
              check := fun _ => .top
              forward := fun _ _ _ => ⟨⟨.bottom _, fun _ m => m.elim⟩, fun _ _ => trivial⟩
              backward := fun _ _ _ _ => .refl _
            }
          | _ => none
      | _ => none
  | .rowLe a b => coreRowPlan a b
  | .effectLe a b => rowPlan a b
  | .bot => some {
      lower := {}
      check := fun _ => .bot
      forward := fun _ _ h => False.elim h
      backward := fun _ _ _ h => False.elim h
    }
  | .top => some {
      lower := {}
      check := fun _ => .top
      forward := fun _ _ _ => ⟨⟨.bottom _, fun _ m => m.elim⟩, fun _ _ => trivial⟩
      backward := fun _ _ _ _ => trivial
    }
  | _ => none

private def collect [DecidableEq Key] {β : Type} (p : F n Key β) :
    (h : β = Option α) → Option (Plan (h ▸ p)) :=
  match p with
  | .and a b => fun h => do
    let x ← collect a h
    let y ← collect b h
    return (by subst β; exact x.join y)
  | q => fun h => by subst β; exact atomPlan q
termination_by structural p

-- When the sibling row H in L ⊆ H ∪ T(x) is open, its complement
-- need not be a row expression. Test the requirement at every upper
-- bound of x instead. Their intersection is only a semantic witness.
private abbrev rowAt (ρ : α → CoreComp n Key) (r : R n Key α) :=
  r.eval (algebra n Key) (rows ρ)

private def singlePath : R n Key (Option α) → Bool
  | .union a b => (independent a && singlePath b) || (independent b && singlePath a)
  | .protect _ _ r | .release _ _ r | .residual _ r => singlePath r
  | _ => true

private theorem row_mono (r : R n Key (Option α)) (ρ : α → CoreComp n Key)
    (x y : CoreComp n Key) (h : Included x.2 y.2) :
    Included (rowAt (bindSlot ρ x) r) (rowAt (bindSlot ρ y) r) := by
  apply RecursiveRows.eval_mono r
  intro i
  cases i with
  | none => exact h
  | some => exact fun _ m => m

-- An occurrence in both images must have the same preimage. At a union,
-- only one branch may depend on x, so either observation of the other
-- branch already suffices.
private theorem row_meet (r : R n Key (Option α)) (path : singlePath r)
    (ρ : α → CoreComp n Key) (x : CoreComp n Key) (v w : RecursiveRows.SetRow n Key)
    (o : Occurrence n Key) :
    rowAt (bindSlot ρ (x.1, v)) r o → rowAt (bindSlot ρ (x.1, w)) r o →
    rowAt (bindSlot ρ (x.1, fun i => v i ∧ w i)) r o := by
  induction r generalizing o with
  | var i =>
    cases i with
    | none => exact fun m m' => ⟨m, m'⟩
    | some => exact fun m _ => m
  | empty | head => exact fun m _ => m
  | protect i p r ih =>
    rintro ⟨u, m, rfl⟩ ⟨t, m', e⟩
    have eq := InfiniteRowHygiene.protect_injective i p e
    subst t
    exact ⟨u, ih path u m m', rfl⟩
  | release i p r ih =>
    rintro ⟨u, m, rfl⟩ ⟨t, m', e⟩
    have eq := InfiniteRowHygiene.release_injective i p e
    subst t
    exact ⟨u, ih path u m m', rfl⟩
  | residual ks r ih => exact fun m m' => ⟨ih path o m.1 m'.1, m.2⟩
  | union a b ia ib =>
    simp only [singlePath, Bool.or_eq_true, Bool.and_eq_true] at path
    simp only [rowAt, RowExpr.eval]
    rcases path with ⟨h, p⟩ | ⟨h, p⟩
    · rw [← independent_eval a h ρ, ← independent_eval a h ρ, ← independent_eval a h ρ]
      exact fun m m' => m.elim Or.inl fun y => m'.elim Or.inl fun z => .inr (ib p o y z)
    · rw [← independent_eval b h ρ, ← independent_eval b h ρ, ← independent_eval b h ρ]
      exact fun m m' => m.elim (fun y => m'.elim (fun z => .inl (ia p o y z)) Or.inr) Or.inr

private def meetRows (ρ : α → CoreComp n Key) (a : R n Key α) :
    List (R n Key α) → RecursiveRows.SetRow n Key
  | [] => rowAt ρ a
  | b :: bs => fun o => rowAt ρ b o ∧ meetRows ρ a bs o

private theorem meetRows_exact (ρ : α → CoreComp n Key) (a : R n Key α)
    (bs : List (R n Key α)) (o : Occurrence n Key) :
    meetRows ρ a bs o ↔ ∀ b ∈ a :: bs, rowAt ρ b o := by
  induction bs with
  | nil => simp [meetRows]
  | cons b bs ih => simp only [meetRows, ih, List.forall_mem_cons, and_left_comm]

private def testBounds (l r : R n Key (Option α)) (a : R n Key α) :
    List (R n Key α) → F n Key α
  | [] => .effectLe (fill .empty l) (fill a r)
  | b :: bs => both (.effectLe (fill .empty l) (fill b r)) (testBounds l r a bs)

private theorem testBounds_exact (l r : R n Key (Option α)) (h : independent l)
    (path : singlePath r) (ρ : α → CoreComp n Key) (x : CoreComp n Key)
    (a : R n Key α) (bs : List (R n Key α)) :
    Holds ρ (testBounds l r a bs) ↔
      Holds (bindSlot ρ (x.1, meetRows ρ a bs)) (.effectLe l r) := by
  have one (b : R n Key α) : Holds ρ (.effectLe (fill .empty l) (fill b r)) ↔
      Included (rowAt ρ (fill .empty l)) (rowAt (bindSlot ρ (x.1, rowAt ρ b)) r) := by
    have same : rowAt ρ (fill b r) = rowAt (bindSlot ρ (x.1, rowAt ρ b)) r := by
      unfold rowAt fill
      rw [RowExpr.eval_subst]
      congr 1
      funext i
      cases i <;> rfl
    change Included _ (rowAt ρ (fill b r)) ↔ _
    rw [same]
  change _ ↔ Included (rowAt _ l) (rowAt _ r)
  unfold rowAt
  rw [← independent_eval l h ρ]
  induction bs with
  | nil => exact one a
  | cons b bs ih =>
    rw [testBounds, both_exact, one b, ih]
    constructor
    · exact fun m o e => row_meet r path ρ x _ _ o (m.1 o e) (m.2 o e)
    · exact fun m => ⟨fun o e => row_mono r ρ (x.1, meetRows ρ a (b :: bs)) _ (fun _ y => y.1) o (m o e),
        fun o e => row_mono r ρ (x.1, meetRows ρ a (b :: bs)) _ (fun _ y => y.2) o (m o e)⟩

-- Keep the value component in the ordinary projection pass. For the
-- row component collect direct upper bounds, then discharge the other
-- inequalities against the same list, irrespective of conjunction order.
private structure Upper (p : F n Key (Option α)) where
  bounds : List (R n Key α)
  prepare : R n Key α → List (R n Key α) → F n Key (Option α)
  upper : ∀ ρ x, Holds (bindSlot ρ x) p → ∀ b ∈ bounds, Included x.2 (rowAt ρ b)
  forward : ∀ ρ x a bs, Holds (bindSlot ρ x) p → Included x.2 (meetRows ρ a bs) →
    Holds (bindSlot ρ x) (prepare a bs)
  backward : ∀ ρ x a bs, (∀ b ∈ bounds, Included (meetRows ρ a bs) (rowAt ρ b)) →
    Holds (bindSlot ρ x) (prepare a bs) → Holds (bindSlot ρ (x.1, meetRows ρ a bs)) p

private def Upper.join {p q : F n Key (Option α)} (u : Upper p) (v : Upper q) :
    Upper (.and p q) where
  bounds := u.bounds ++ v.bounds
  prepare a bs := both (u.prepare a bs) (v.prepare a bs)
  upper ρ x h b e := (List.mem_append.mp e).elim (u.upper ρ x h.1 b) (v.upper ρ x h.2 b)
  forward ρ x a bs h e := (both_exact _ _ _).mpr
    ⟨u.forward ρ x a bs h.1 e, v.forward ρ x a bs h.2 e⟩
  backward ρ x a bs h e := by
    obtain ⟨l, r⟩ := (both_exact _ _ _).mp e
    exact ⟨u.backward ρ x a bs (fun b m => h b (List.mem_append_left _ m)) l,
      v.backward ρ x a bs (fun b m => h b (List.mem_append_right _ m)) r⟩

private def cap (r : R n Key (Option α)) (h : independent r) :
    Upper (.effectLe (.var none) r) where
  bounds := [fill .empty r]
  prepare _ _ := .top
  upper ρ x e b m := by
    rw [List.mem_singleton.mp m, rowAt, independent_eval _ h ρ x]
    exact e
  forward _ _ _ _ _ _ := trivial
  backward ρ x a bs m _ := by
    have e := m _ (List.mem_singleton_self _)
    rw [rowAt, independent_eval _ h ρ (x.1, meetRows ρ a bs)] at e
    exact e

private def requirement (l r : R n Key (Option α)) (h : independent l) (path : singlePath r) :
    Upper (.effectLe l r) where
  bounds := []
  prepare a bs := (testBounds l r a bs).rename some
  upper _ _ _ _ m := nomatch m
  forward ρ x a bs e inc := by
    simp only [Holds, Formula.holds_rename]
    apply (testBounds_exact l r h path ρ x a bs).mpr
    intro o m
    apply row_mono r ρ x _ inc o
    apply e o
    erw [← independent_eval l h ρ x]
    erw [← independent_eval l h ρ] at m
    exact m
  backward ρ x a bs _ e := by
    simp only [Holds, Formula.holds_rename] at e
    exact (testBounds_exact l r h path ρ x a bs).mp e

private def rowUpper (l r : R n Key (Option α)) : Option (Upper (.effectLe l r)) :=
  if h : independent l then
    if path : singlePath r then some (requirement l r h path) else none
  else match l with
    | .var none => if h : independent r then some (cap r h) else none
    | _ => none

private def fixed (p : F n Key (Option α))
    (h : ∀ ρ x v, Holds (bindSlot ρ x) p → Holds (bindSlot ρ (x.1, v)) p) :
    Upper p where
  bounds := []
  prepare _ _ := p
  upper _ _ _ _ m := nomatch m
  forward _ _ _ _ e _ := e
  backward ρ x _ _ _ := h ρ x _

private def rowIndependentTy (t : TyTerm (Option α)) : Bool :=
  match t with
  | .var none => true
  | _ => outer t

private theorem rowIndependentTy_eval (t : TyTerm (Option α)) (h : rowIndependentTy t)
    (ρ : α → CoreComp n Key) (x : CoreComp n Key) (v : RecursiveRows.SetRow n Key) :
    t.eval (Model n Key) (bindSlot ρ (x.1, v)) = t.eval (Model n Key) (bindSlot ρ x) := by
  unfold rowIndependentTy at h
  split at h
  · rfl
  · rw [← outer_eval t h ρ, ← outer_eval t h ρ x]

private def upperAtom : (p : F n Key (Option α)) → Option (Upper p)
  | .tyLe a b => if h : rowIndependentTy a && rowIndependentTy b then some (fixed _ (by
      intro ρ x v e
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      simp only [Holds, Formula.Holds, rowIndependentTy_eval a ha ρ x v, rowIndependentTy_eval b hb ρ x v]
      exact e)) else none
  | .effectLe l r => rowUpper l r
  | .rowLe a b => do
    let u ← rowUpper (n := n) (Key := Key) (fromCoreRow a) (fromCoreRow b)
    return {
      bounds := u.bounds
      prepare := u.prepare
      upper := fun ρ x e => u.upper ρ x ((coreRow_exact a b _).mpr e)
      forward := fun ρ x c cs e => u.forward ρ x c cs ((coreRow_exact a b _).mpr e)
      backward := fun ρ x c cs h e => (coreRow_exact a b _).mp (u.backward ρ x c cs h e)
    }
  | .top => some (fixed _ (fun _ _ _ e => e))
  | .bot => some (fixed _ (fun _ _ _ e => e))
  | _ => none

private def collectUpper {β : Type} (p : F n Key β) :
    (h : β = Option α) → Option (Upper (h ▸ p)) :=
  match p with
  | .and a b => fun h => do
    let x ← collectUpper a h
    let y ← collectUpper b h
    return (by subst β; exact x.join y)
  | q => fun h => by subst β; exact upperAtom q
termination_by structural p

private theorem Upper.exact {p : F n Key (Option α)} (u : Upper p)
    (a : R n Key α) (bs : List (R n Key α)) (e : u.bounds = a :: bs)
    (ρ : α → CoreComp n Key) :
    Holds ρ (.existsSlot (u.prepare a bs)) ↔ Holds ρ (.existsSlot p) := by
  constructor
  · rintro ⟨x, h⟩
    refine ⟨_, u.backward ρ x a bs ?_ h⟩
    rw [e]
    exact fun b hb o m => (meetRows_exact ρ a bs o).mp m b hb
  · rintro ⟨x, h⟩
    refine ⟨x, u.forward ρ x a bs h ?_⟩
    have upper := u.upper ρ x h
    rw [e] at upper
    exact fun o m => (meetRows_exact ρ a bs o).mpr (fun b hb => upper b hb o m)

private def viaUpper [DecidableEq Key] (p : F n Key (Option α)) :
    Option { q : F n Key α // ∀ ρ, Holds ρ q ↔ Holds ρ (.existsSlot p) } := do
  let u ← collectUpper p rfl
  match e : u.bounds with
  | [] => none
  | a :: bs => do
    let plan ← collect (u.prepare a bs) rfl
    return ⟨plan.close, fun ρ => (plan.exact ρ).trans (u.exact a bs e ρ)⟩

private def project [DecidableEq Key] (p : F n Key (Option α)) : F n Key α :=
  match collect p rfl with
  | none => match viaUpper p with
    | none => .existsSlot p
    | some q => q.val
  | some plan => plan.close

private theorem project_exact [DecidableEq Key] (p : F n Key (Option α)) (ρ : α → CoreComp n Key) :
    Holds ρ (project p) ↔ Holds ρ (.existsSlot p) := by
  unfold project
  split
  · split
    · rfl
    · rename_i q _; exact q.property ρ
  · exact Plan.exact _ ρ

-- Hoist only across conjunction. Lift the sibling at every fresh slot.
private def withLeft {α : Type} (p q : F n Key α) : F n Key α :=
  match p with
  | .existsSlot body => .existsSlot (withLeft body (q.rename some))
  | a => both a q
termination_by structural p

private theorem withLeft_exact (p q : F n Key α) (ρ : α → CoreComp n Key) :
    Holds ρ (withLeft p q) ↔ Holds ρ p ∧ Holds ρ q := by
  induction p with
  | existsSlot p ih =>
    simp only [withLeft, Holds, Formula.Holds]
    have step (x : CoreComp n Key) := ih (q.rename some) (bindSlot ρ x)
    simp only [Holds, bindSlot, Formula.holds_rename] at step
    exact (exists_congr step).trans (exists_and_right (b := Holds ρ q))
  | _ => exact both_exact _ _ ρ

private def gather {α : Type} (p q : F n Key α) : F n Key α :=
  match q with
  | .existsSlot body => .existsSlot (gather (p.rename some) body)
  | b => withLeft p b
termination_by structural q

private theorem gather_exact (p q : F n Key α) (ρ : α → CoreComp n Key) :
    Holds ρ (gather p q) ↔ Holds ρ p ∧ Holds ρ q := by
  induction q with
  | existsSlot q ih =>
    simp only [gather, Holds, Formula.Holds]
    have step (x : CoreComp n Key) := ih (p.rename some) (bindSlot ρ x)
    simp only [Holds, bindSlot, Formula.holds_rename] at step
    exact (exists_congr step).trans (exists_and_left (b := Holds ρ p))
  | _ => exact withLeft_exact _ _ ρ

private def cross (σ : β → Option α) : Option β → Option (Option α)
  | none => some none
  | some i => (σ i).map some

private theorem cross_env (σ : β → Option α) (ρ : α → CoreComp n Key) (x y : CoreComp n Key) :
    bindSlot (bindSlot ρ y) x ∘ cross σ = bindSlot (bindSlot ρ x ∘ σ) y := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    change bindSlot (bindSlot ρ y) x ((σ i).map some) = bindSlot ρ x (σ i)
    cases σ i <;> rfl

-- Move the selected slot through the prefix of retained existentials.
private def eliminate [DecidableEq Key] {α β : Type} (p : F n Key β) (σ : β → Option α) : F n Key α :=
  match p with
  | .existsSlot body => .existsSlot (eliminate body (cross σ))
  | q => project (q.rename σ)
termination_by structural p

private theorem eliminate_exact [DecidableEq Key] {β : Type} (p : F n Key β) (σ : β → Option α)
    (ρ : α → CoreComp n Key) :
    Holds ρ (eliminate p σ) ↔ ∃ x, Holds (bindSlot ρ x ∘ σ) p := by
  induction p generalizing α with
  | existsSlot p ih =>
    change (∃ y, Holds (bindSlot ρ y) (eliminate p (cross σ))) ↔
      ∃ x y, Holds (bindSlot (bindSlot ρ x ∘ σ) y) p
    refine (exists_congr fun y => (ih (cross σ) (bindSlot ρ y)).trans ?_).trans exists_comm
    exact exists_congr fun x => (congrArg (fun env => Holds env p) (cross_env σ ρ x y)).to_iff
  | _ =>
    refine (project_exact _ ρ).trans ?_
    exact exists_congr fun x => Formula.holds_rename _ _ _ σ (bindSlot ρ x)

variable [DecidableEq Key]

private def compareRows (a b : R n Key α) : F n Key α :=
  if closed a && closed b then
    if occurrences a ⊆ occurrences b then .top else .bot
  else .effectLe a b

private theorem compareRows_exact (a b : R n Key α) (ρ : α → CoreComp n Key) :
    Holds ρ (compareRows a b) ↔ Holds ρ (.effectLe a b) := by
  unfold compareRows
  split
  · rename_i fixed
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp fixed
    have yes : occurrences a ⊆ occurrences b ↔ Holds ρ (.effectLe a b) :=
      ⟨fun sub k h => (closed_exact b hb ρ k).mpr (sub ((closed_exact a ha ρ k).mp h)),
       fun sub _ h => (closed_exact b hb ρ _).mp (sub _ ((closed_exact a ha ρ _).mpr h))⟩
    refine Iff.trans ?_ yes
    split
    · exact ⟨fun _ => by assumption, fun _ => trivial⟩
    · exact ⟨False.elim, by assumption⟩
  · rfl

private def sweep {α : Type} : F n Key α → F n Key α
  | .and a b => gather (sweep a) (sweep b)
  | .or a b => .or (sweep a) (sweep b)
  | .tyLe a b => compareTy a b
  | .effectLe a b => compareRows a b
  | .rowLe a b => compareRows (fromCoreRow a) (fromCoreRow b)
  | .existsSlot p => eliminate (sweep p) id
  | p => p

private theorem sweep_exact (p : F n Key α) (ρ : α → CoreComp n Key) :
    Holds ρ (sweep p) ↔ Holds ρ p := by
  induction p with
  | and a b ia ib => exact (gather_exact _ _ ρ).trans (and_congr (ia ρ) (ib ρ))
  | or a b ia ib => exact or_congr (ia ρ) (ib ρ)
  | tyLe a b => exact compareTy_exact ρ a b
  | effectLe a b => exact compareRows_exact a b ρ
  | rowLe a b => exact (compareRows_exact _ _ ρ).trans (coreRow_exact a b ρ)
  | existsSlot p ih =>
    exact (eliminate_exact (sweep p) id ρ).trans (exists_congr fun x => ih (bindSlot ρ x))
  | _ => rfl

def locals : {β : Type} → Formula Key (Fin n) β → Nat
  | _, .existsSlot p => 1 + locals p
  | _, .and p q | _, .or p q => locals p + locals q
  | _, _ => 0

/-- Eliminating one slot can expose an arrow comparison needed to
project another. Revisit the formula only on strict progress. -/
private def saturate (p : Formula Key (Fin n) α) : Formula Key (Fin n) α :=
  let q := sweep p
  if locals q < locals p then saturate q else q
termination_by locals p

private theorem saturate_exact (p : Formula Key (Fin n) α) (ρ : α → CoreComp n Key) :
    (saturate p).Holds (Model n Key) (rowView n Key) ρ ↔
      p.Holds (Model n Key) (rowView n Key) ρ := by
  fun_induction saturate p with
  | case1 _ _ _ ih => exact ih.trans (sweep_exact _ ρ)
  | case2 => exact sweep_exact _ ρ

-- Existential elimination cannot inspect a disjunction under a
-- conjunction. Retry only when every case can be solved independently.
private def hasChoice {α : Type} : F n Key α → Bool
  | .or .. => true
  | .and p q => hasChoice p || hasChoice q
  | .existsSlot p => hasChoice p
  | _ => false

/-- Stop before forming a cross product. Each application of this pass
is limited to four branches, independently of the size of the input. -/
private def alternatives {α : Type} : F n Key α → Option (List (F n Key α))
  | .and p q => do
    let xs ← alternatives p
    let ys ← alternatives q
    if xs.length * ys.length ≤ 4 then
      some (xs.flatMap fun x => ys.map (Formula.and x))
    else none
  | .or p q => do
    let xs ← alternatives p
    let ys ← alternatives q
    if xs.length + ys.length ≤ 4 then some (xs ++ ys) else none
  | .existsSlot p => (alternatives p).map (List.map Formula.existsSlot)
  | p => some [p]

#guard
  let branch : F 1 Nat Empty := .or .top .bot
  let four := Formula.and branch branch
  (alternatives four).map List.length == some 4 &&
    (alternatives (.or four branch)).isNone && (alternatives (.and four branch)).isNone

omit [DecidableEq Key] in
private theorem alternatives_exact (p : F n Key α) (ρ : α → CoreComp n Key)
    (ps : List (F n Key α)) (ok : alternatives p = some ps) :
    (∃ q ∈ ps, Holds ρ q) ↔ Holds ρ p := by
  induction p with
  | and a b ia ib =>
    cases x : alternatives a with
    | none => simp [alternatives,x] at ok
    | some xs =>
      cases y : alternatives b with
      | none => simp [alternatives,x,y] at ok
      | some ys =>
        by_cases small : xs.length * ys.length ≤ 4
        · simp [alternatives,x,y,small] at ok
          subst ps
          change _ ↔ Holds ρ a ∧ Holds ρ b
          rw [← ia ρ xs x,← ib ρ ys y]
          constructor
          · rintro ⟨q,m,h⟩
            obtain ⟨u,mu,found⟩ := List.mem_flatMap.mp m
            obtain ⟨v,mv,rfl⟩ := List.mem_map.mp found
            exact ⟨⟨u,mu,h.1⟩,⟨v,mv,h.2⟩⟩
          · rintro ⟨⟨u,mu,hu⟩,⟨v,mv,hv⟩⟩
            exact ⟨.and u v,List.mem_flatMap.mpr ⟨u,mu,List.mem_map.mpr ⟨v,mv,rfl⟩⟩,hu,hv⟩
        · simp [alternatives,x,y,small] at ok
  | or a b ia ib =>
    cases x : alternatives a with
    | none => simp [alternatives,x] at ok
    | some xs =>
      cases y : alternatives b with
      | none => simp [alternatives,x,y] at ok
      | some ys =>
        by_cases small : xs.length + ys.length ≤ 4
        · simp [alternatives,x,y,small] at ok
          subst ps
          change _ ↔ Holds ρ a ∨ Holds ρ b
          rw [← ia ρ xs x,← ib ρ ys y]
          simp only [List.mem_append,or_and_right,exists_or]
        · simp [alternatives,x,y,small] at ok
  | existsSlot p ih =>
    cases x : alternatives p with
    | none => simp [alternatives,x] at ok
    | some xs =>
      simp [alternatives,x] at ok
      subst ps
      constructor
      · rintro ⟨q,m,h⟩
        obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
        obtain ⟨v,hv⟩ := h
        exact ⟨v,(ih (bindSlot ρ v) xs x).mp ⟨u,mu,hv⟩⟩
      · rintro ⟨v,hv⟩
        obtain ⟨u,mu,hu⟩ := (ih (bindSlot ρ v) xs x).mpr hv
        exact ⟨_,List.mem_map.mpr ⟨u,mu,rfl⟩,v,hu⟩
  | _ => simp [alternatives] at ok; subst ps; simp

private def retry : List (F n Key α) → F n Key α
  | [] => .bot
  | p :: ps => .or (saturate p) (retry ps)

private theorem retry_exact (ps : List (F n Key α)) (ρ : α → CoreComp n Key) :
    Holds ρ (retry ps) ↔ ∃ p ∈ ps, Holds ρ p := by
  induction ps with
  | nil => simp [Holds,retry,Formula.Holds]
  | cons p ps ih =>
    change (Holds ρ (saturate p) ∨ Holds ρ (retry ps)) ↔ _
    rw [ih]
    refine (or_congr (saturate_exact p ρ) Iff.rfl).trans ?_
    simp

private def discharge (q : F n Key α) : F n Key α :=
  if locals q > 0 && hasChoice q then
    match alternatives q with
    | some ps => let r := retry ps; if locals r = 0 then r else q
    | none => q
  else q

private theorem discharge_exact (p : F n Key α) (ρ : α → CoreComp n Key) :
    Holds ρ (discharge p) ↔ Holds ρ p := by
  unfold discharge
  split
  · cases h : alternatives p with
    | none => rfl
    | some ps =>
      dsimp
      split
      · exact (retry_exact ps ρ).trans (alternatives_exact p ρ ps h)
      · rfl
  · rfl

def propagate (p : Formula Key (Fin n) α) : Formula Key (Fin n) α :=
  discharge (saturate p)

theorem propagate_exact (p : Formula Key (Fin n) α) (ρ : α → CoreComp n Key) :
    (propagate p).Holds (Model n Key) (rowView n Key) ρ ↔
      p.Holds (Model n Key) (rowView n Key) ρ :=
  (discharge_exact (saturate p) ρ).trans (saturate_exact p ρ)

end Projection

def infer [DecidableEq Key] (ctx : SchemeEnv Key (Fin n) α) (block : Block n Key Atom Γ s) :
    Scheme Key (Fin n) α :=
  Projection.propagate (constraints ctx.lift block (CompTerm.var none))

def SafePrefix (result : CoreComp n Key) : Nat → Tree n Key Atom s → Prop
  | 0, _ => True
  | _ + 1, .pure value => TypeHolds result.1 s value
  | depth + 1, .request mark _ resume =>
      result.2 mark ∧ ∀ answer, SafePrefix result depth (resume answer)

private abbrev Related (ρ : α → Comp (Model n Key))
    (ctx : SchemeEnv Key (Fin n) α) (bs : List (CoreBinding n Key)) :=
  RecursiveEffects.EnvRel (Model n Key) (rowView n Key) (signatures n Key) ρ ctx bs

private theorem term_correct (term : Expr n Key Atom Γ s) {ρ : α → Comp (Model n Key)}
    {ctx bs} (related : Related ρ ctx bs) (out : CompTerm α) :
    (generate (signatureTerms Key α) ctx (erase term) out).Holds
      (Model n Key) (rowView n Key) ρ ↔ CoreTyping bs (erase term) (out.eval (Model n Key) ρ) :=
  RecursiveEffects.generate_models_iff_typing _ _ _ _ _ _ _ _ _ related (fun _ => rfl)

/-- Declarative typing for resolved sequences. A value has at least one
pure typing, even if unused. A computation has one shared value type,
and its effects are charged once, at the binding. -/
def Block.Typing {Γ : List Shape} : Block n Key Atom Γ s →
    List (CoreBinding n Key) → CoreComp n Key → Prop
  | .last term, bs, c => CoreTyping bs (erase term) c
  | .bind stages rhs body, bs, c =>
    if nonexpansive stages (erase rhs) then
      (∃ t, CoreTyping bs (erase rhs) (Comp.pure (Model n Key) t)) ∧
      body.Typing (.poly (erase rhs) bs :: bs) c
    else
      ∃ a b : CoreComp n Key, CoreTyping bs (erase rhs) a ∧
        body.Typing (.mono (Comp.pure (Model n Key) a.1) :: bs) b ∧
        Comp.le (Model n Key) (b.1, (Model n Key).join a.2 b.2) c

private theorem constraints_exact (block : Block n Key Atom Γ s)
    {ρ : α → Comp (Model n Key)} {ctx bs} (related : Related ρ ctx bs) (out : CompTerm α) :
    (constraints ctx block out).Holds (Model n Key) (rowView n Key) ρ ↔
      block.Typing bs (out.eval (Model n Key) ρ) := by
  induction block generalizing α ρ ctx bs with
  | last term => exact term_correct term related out
  | bind stages rhs body ih =>
      simp only [constraints, Block.Typing]
      split
      · have valueTyping (c : Comp (Model n Key)) :
            (generate (signatureTerms Key (Option α)) ctx.lift (erase rhs)
              (CompTerm.pure (.var none))).Holds (Model n Key) (rowView n Key) (extend ρ c) ↔
            CoreTyping bs (erase rhs) (Comp.pure (Model n Key) c.1) := by
          simpa only [CompTerm.eval_pure, TyTerm.eval, extend_none] using
            term_correct rhs (related.lift c) (CompTerm.pure (.var none))
        have poly (c : Comp (Model n Key)) :
            (template ctx (erase rhs)).Holds (Model n Key) (rowView n Key) (extend ρ c) ↔
              CoreBindingTyping (.poly (erase rhs) bs) c := by
          simp only [template, Formula.Holds, valueTyping, RowTerm.eval, extend_none,
            CoreBindingTyping, BindingTyping.poly_iff]
        simp only [Formula.Holds]
        refine and_congr ?_ (ih (related.cons poly) out)
        exact ⟨fun ⟨c, h⟩ => ⟨c.1, (valueTyping c).mp h⟩,
          fun ⟨t, h⟩ => ⟨Comp.pure (Model n Key) t, (valueTyping _).mpr h⟩⟩
      · simp only [Formula.Holds]
        refine exists_congr fun a => exists_congr fun b => ?_
        have lifted := (related.lift a).lift b
        have first := term_correct rhs lifted fresh₀
        have rest := ih (lifted.mono (CompTerm.pure fresh₀.ty)) fresh₁
        simp only [fresh₀, fresh₁, CompTerm.var,
          TyTerm.eval, extend_none, extend_some, CompTerm.eval, RowTerm.eval] at first rest
        refine and_congr first (and_congr rest ?_)
        simp [Formula.compLe, Formula.Holds, Comp.le, CompTerm.eval, CompTerm.var,
          CompTerm.rename, fresh₀, fresh₁, lift₂, TyTerm.eval, RowTerm.eval, Function.comp_def]

variable [DecidableEq Key]

-- One pure typing forces a single returned value. Every other typing
-- of the same lexical binding then describes that very value.
private theorem shared_value {a : Shape} (rhs : Expr n Key Atom Γ a)
    {bs : List (CoreBinding n Key)} {t : CoreType n Key}
    (first : CoreTyping bs (erase rhs) (Comp.pure (Model n Key) t))
    {runtime : Env (Tree n Key Atom) Γ} (environment : Environment bs runtime) :
    ∃ v, eval runtime rhs = .pure v ∧ ∀ c,
      CoreBindingTyping (.poly (erase rhs) bs) c → TypeHolds c.1 a v := by
  have valid := erasure_typing_sound rhs _ _ first runtime environment
  obtain ⟨v, evaluation⟩ := empty_bound_is_pure _ valid.1
  refine ⟨v, evaluation, ?_⟩
  intro c checked
  cases checked with
  | poly typed _ =>
    have instanceValid := erasure_typing_sound rhs _ _ typed runtime environment
    rw [evaluation] at instanceValid
    exact instanceValid.2

private theorem block_correct (block : Block n Key Atom Γ s)
    {bs : List (CoreBinding n Key)} {c : CoreComp n Key} (typed : block.Typing bs c)
    (runtime : Env (Tree n Key Atom) Γ) (environment : Environment bs runtime) :
    CompHolds c (eval runtime (code block)) := by
  induction block generalizing bs c with
  | last term => exact erasure_typing_sound term _ _ typed runtime environment
  | bind stages rhs body ih =>
      simp only [code, eval]
      simp only [Block.Typing] at typed
      split at typed
      · obtain ⟨⟨_, first⟩, rest⟩ := typed
        obtain ⟨v, evaluation, all⟩ := shared_value rhs first environment
        simp only [evaluation, Computation.bind]
        exact ih rest _ (environment.cons _ _ (fun c h => comp_pure c v (all c h)))
      · obtain ⟨a, b, first, rest, upper⟩ := typed
        apply comp_mono upper
        apply comp_bind (erasure_typing_sound rhs _ _ first runtime environment)
        intro v valid
        let stored := Comp.pure (Model n Key) a.1
        exact ih rest _ (environment.mono stored (.pure v) (comp_pure stored v valid))

/-- Denotation of the public context. The symbolic and declarative
environments have the same lookups and the runtime supplies each one. -/
def EnvRel (ctx : SchemeEnv Key (Fin n) α) (ρ : α → Comp (Model n Key))
    (runtime : Env (Tree n Key Atom) Γ) : Prop :=
  ∃ bs, Related ρ ctx bs ∧ Environment bs runtime

@[irreducible] def Instance (scheme : Scheme Key (Fin n) α) (ρ : α → Comp (Model n Key))
    (result : Comp (Model n Key)) : Prop :=
  scheme.Holds (Model n Key) (rowView n Key) (extend ρ result)

/-- Generation and propagation preserve exactly the allowed instances,
including the shared type of a weak binding. No runtime premise is needed. -/
theorem infer_exact (ctx : SchemeEnv Key (Fin n) α) (block : Block n Key Atom Γ s)
    (ρ : α → CoreComp n Key) (result : CoreComp n Key) (bs : List (CoreBinding n Key))
    (related : RecursiveEffects.EnvRel (Model n Key) (rowView n Key) (signatures n Key)
      ρ ctx bs) :
    Instance (infer ctx block) ρ result ↔ block.Typing bs result := by
  unfold Instance infer
  refine (Projection.propagate_exact _ (extend (m := Model n Key) ρ result)).trans ?_
  exact constraints_exact block (related.lift result) (CompTerm.var none)

/-- Specialization keeps the captured slots and propagates the requested
result through the same constraints. -/
def specialize (scheme : Scheme Key (Fin n) α) (target : CompTerm α) : Formula Key (Fin n) α :=
  Projection.propagate (scheme.instantiate target)

theorem specialize_exact (scheme : Scheme Key (Fin n) α) (target : CompTerm α)
    (ρ : α → CoreComp n Key) :
    (specialize scheme target).Holds (Model n Key) (rowView n Key) ρ ↔
      Instance scheme ρ (target.eval (Model n Key) ρ) := by
  unfold Instance
  exact (Projection.propagate_exact _ ρ).trans
    (Scheme.holds_instantiate (Model n Key) (rowView n Key) ρ scheme target)

/-- Reuse the propagated scheme of the definition at a value binding.
Only the result slot is tested at the empty row. Captures stay shared.
The caller must still establish that the scheme has an instance. -/
def generalize {a : Shape} (ctx : SchemeEnv Key (Fin n) α) (stages : Stages)
    (rhs : Expr n Key Atom Γ a) : Option (Scheme Key (Fin n) α) :=
  if nonexpansive stages (erase rhs) then
    let inferred := infer ctx (.last rhs)
    some (specialize (inferred.rename (Option.map some)) (.pure (.var none)))
  else none

private theorem generalized_binding {a : Shape} {ctx : SchemeEnv Key (Fin n) α}
    {stages : Stages} {rhs : Expr n Key Atom Γ a} {scheme : Scheme Key (Fin n) α}
    (exported : generalize ctx stages rhs = some scheme)
    {ρ : α → CoreComp n Key} {bs} (related : Related ρ ctx bs) :
    nonexpansive stages (erase rhs) ∧ ∀ c, Instance scheme ρ c ↔
      CoreBindingTyping (.poly (erase rhs) bs) c := by
  unfold generalize at exported
  split at exported
  · rename_i eligible
    cases Option.some.inj exported
    refine ⟨eligible, fun c => ?_⟩
    unfold Instance
    erw [specialize_exact]
    unfold Instance
    erw [Formula.holds_rename]
    have same : extend (m := Model n Key) (extend ρ c)
        ((CompTerm.pure (.var (none : Option α))).eval (Model n Key) (extend ρ c)) ∘
        Option.map some = extend ρ (Comp.pure (Model n Key) c.1) := by
      funext i
      cases i <;> rfl
    rw [same, CoreBindingTyping, BindingTyping.poly_iff]
    have eq := infer_exact ctx (.last rhs) ρ (Comp.pure (Model n Key) c.1) bs related
    unfold Instance at eq
    exact eq.trans ⟨fun t => ⟨t, fun _ m => m.elim⟩, And.left⟩
  · contradiction

/-- Separately inferring a generalizable definition and its client has
exactly the instances of the whole block, even for an unused binding. -/
theorem infer_bind_exact {a : Shape} {ctx : SchemeEnv Key (Fin n) α}
    {stages : Stages} {rhs : Expr n Key Atom Γ a} {scheme : Scheme Key (Fin n) α}
    (exported : generalize ctx stages rhs = some scheme)
    (body : Block n Key Atom (a :: Γ) s) (ρ : α → CoreComp n Key) (result : CoreComp n Key)
    (bs : List (CoreBinding n Key))
    (related : RecursiveEffects.EnvRel (Model n Key) (rowView n Key) (signatures n Key)
      ρ ctx bs) :
    Instance (infer ctx (.bind stages rhs body)) ρ result ↔
      (∃ c, Instance scheme ρ c) ∧ Instance (infer (scheme :: ctx) body) ρ result := by
  obtain ⟨eligible, agrees⟩ := generalized_binding exported related
  have lifted := related.cons (b := .poly (erase rhs) bs) (s := scheme)
    (fun c => by unfold Instance at agrees; exact agrees c)
  rw [infer_exact _ _ _ _ _ related, infer_exact _ _ _ _ _ lifted, Block.Typing]
  simp only [eligible, ↓reduceIte]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨t, first⟩
    exact ⟨Comp.pure (Model n Key) t, (agrees _).mpr (.poly first (fun _ m => m))⟩
  · rintro ⟨c, h⟩
    cases (agrees c).mp h with
    | poly first _ => exact ⟨_, first⟩

/-- The client environment follows from the outer environment and one
instance of the exported scheme. The value precedes the quantifier over
clients' instances, including their choices of latent rows. -/
theorem EnvRel.generalizeValue {a : Shape} {ctx : SchemeEnv Key (Fin n) α}
    {stages : Stages} {rhs : Expr n Key Atom Γ a} {scheme : Scheme Key (Fin n) α}
    (exported : generalize ctx stages rhs = some scheme)
    {ρ : α → CoreComp n Key} {runtime : Env (Tree n Key Atom) Γ}
    (inputs : EnvRel ctx ρ runtime) (inhabited : ∃ c, Instance scheme ρ c) :
    ∃ v, eval runtime rhs = .pure v ∧
      (∀ c, Instance scheme ρ c → TypeHolds c.1 a v) ∧
      EnvRel (scheme :: ctx) ρ (Env.cons (.pure v) runtime) := by
  obtain ⟨bs, related, environment⟩ := inputs
  obtain ⟨_, agrees⟩ := generalized_binding exported related
  obtain ⟨c, h⟩ := inhabited
  cases (agrees c).mp h with
  | poly first _ =>
    obtain ⟨v, ev, all⟩ := shared_value rhs first environment
    refine ⟨v, ev, fun t m => all t ((agrees t).mp m), .poly (erase rhs) bs :: bs, ?_, ?_⟩
    · unfold Instance at agrees
      exact related.cons agrees
    · exact environment.cons _ _ (fun t m => comp_pure _ _ (all t m))

/-- Open resolved blocks, all instances and all finite observations.
Payload and answer have the single atomic carrier of OperationalTyping.
This is soundness of the constraints. Satisfiability and preservation
by Rust's finite representation are separate proof obligations. -/
theorem sound (ctx : SchemeEnv Key (Fin n) α) (block : Block n Key Atom Γ s)
    (ρ : α → Comp (Model n Key)) (result : Comp (Model n Key))
    (runtime : Env (Tree n Key Atom) Γ) (depth : Nat)
    (instanceOk : Instance (infer ctx block) ρ result)
    (inputs : EnvRel ctx ρ runtime) :
    SafePrefix result depth (eval runtime (code block)) := by
  obtain ⟨bs, related, environment⟩ := inputs
  have typed := (infer_exact ctx block ρ result bs related).mp instanceOk
  have valid := block_correct block typed runtime environment
  suffices observe : ∀ (d : Nat) (tree : Tree n Key Atom s),
      CompHolds result tree → SafePrefix result d tree from observe depth _ valid
  intro d
  induction d with
  | zero => exact fun _ _ => trivial
  | succ d ih =>
      intro tree h
      cases tree with
      | pure v => exact h.2
      | request mark payload resume =>
          exact ⟨h.1.1, fun answer => ih (resume answer) ⟨h.1.2 answer, h.2 answer⟩⟩

/-- Derive safety from the two separate inference results. No safety
or environment premise for the definition is supplied by its client. -/
theorem sound_bind {a : Shape} {ctx : SchemeEnv Key (Fin n) α}
    {stages : Stages} {rhs : Expr n Key Atom Γ a} {scheme : Scheme Key (Fin n) α}
    (exported : generalize ctx stages rhs = some scheme)
    (body : Block n Key Atom (a :: Γ) s) (ρ : α → CoreComp n Key) (result : CoreComp n Key)
    (runtime : Env (Tree n Key Atom) Γ) (depth : Nat)
    (inhabited : ∃ c, Instance scheme ρ c)
    (client : Instance (infer (scheme :: ctx) body) ρ result)
    (inputs : EnvRel ctx ρ runtime) :
    SafePrefix result depth (eval runtime (code (.bind stages rhs body))) := by
  obtain ⟨v, evaluation, _, extended⟩ := EnvRel.generalizeValue exported inputs inhabited
  simp only [code, eval, evaluation, Computation.bind]
  exact sound _ body ρ result _ depth client extended

/-- A closed definition and client require only scheme instances. -/
theorem sound_bind_closed {a : Shape} {stages : Stages} {rhs : Expr n Key Atom [] a}
    {scheme : Scheme Key (Fin n) Empty}
    (exported : generalize [] stages rhs = some scheme)
    (body : Block n Key Atom [a] s) (result : CoreComp n Key) (depth : Nat)
    (inhabited : ∃ c, Instance scheme Empty.elim c)
    (client : Instance (infer [scheme] body) Empty.elim result) :
    SafePrefix result depth (eval Env.nil (code (.bind stages rhs body))) :=
  sound_bind exported body Empty.elim result Env.nil depth inhabited client
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩

/-! Evaluate a projected formula at finite signed assignments, in the
same semantics as `sound`. Eliminated slots still range over arbitrary
sets. A retained existential produces no answer, never a rejection. -/
namespace Projection

open StructuralRowResolution (mapRows subtype_map_iff)
open RecursiveRows (ofList)
open InfiniteRowHygiene (Included)

/-- A finite assignment includes both rows of every nested arrow. -/
abbrev Input (n : Nat) (Key : Type) := Comp (SignedStructural.model n Key)

def decode (c : Input n Key) : Comp (Model n Key) := (mapRows ofList c.1, ofList c.2)

-- Structural reflexivity compares even raw record tails. Comparing lists
-- directly there would make reordering an occurrence change the answer.
private def extensional (n : Nat) (Key : Type) : Setoid (Row n Key) where
  r a b := ofList a = ofList b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

private abbrev Code (n : Nat) (Key : Type) := Quotient (extensional n Key)

private def pack (r : Row n Key) : Code n Key := Quotient.mk _ r

private def unpack : Code n Key → RecursiveRows.SetRow n Key :=
  Quotient.lift ofList (fun _ _ h => h)

omit [DecidableEq Key] in
private theorem injective : Function.Injective (unpack (n := n) (Key := Key)) := by
  intro a b
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b => exact fun e => Quotient.sound e

private theorem subset_exact (a b : Row n Key) :
    decide (a ⊆ b) = true ↔ Included (ofList a) (ofList b) :=
  decide_eq_true_iff.trans ⟨fun h _ m => h m, fun h _ m => h _ m⟩

private def subset (a b : Code n Key) : Bool :=
  Quotient.liftOn₂ a b (fun l r => decide (l ⊆ r)) (by
    intro l r s t hl hr
    change ofList l = ofList s at hl
    change ofList r = ofList t at hr
    apply Bool.eq_iff_iff.mpr
    rw [subset_exact, subset_exact, hl, hr])

private theorem subset_correct (a b : Code n Key) :
    subset a b = true ↔ Included (unpack a) (unpack b) := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b => exact subset_exact a b

private instance : DecidableEq (Code n Key) := fun a b =>
  if h : (subset a b && subset b a) = true then
    .isTrue (by
      rw [Bool.and_eq_true, subset_correct, subset_correct] at h
      exact injective (funext fun k => propext ⟨h.1 k, h.2 k⟩))
  else
    .isFalse (by
      rintro rfl
      rw [Bool.and_eq_true, subset_correct] at h
      exact h ⟨fun _ m => m, fun _ m => m⟩)

private def checkType (a b : SignedStructural.Ty n Key) : Bool :=
  StructuralDecisions.check subset (mapRows pack a) (mapRows pack b)

private theorem checkType_exact (a b : SignedStructural.Ty n Key) :
    checkType a b = true ↔
      StructuralBase.Subtype Included (mapRows ofList a) (mapRows ofList b) := by
  rw [checkType, StructuralDecisions.check_exact subset subset_correct
    (fun h g k m => g k (h k m))]
  have eq := subtype_map_iff unpack injective
    (leA := fun l r => Included (unpack l) (unpack r)) (leB := Included)
    (fun _ _ => Iff.rfl) (fun h g k m => g k (h k m)) (mapRows pack a) (mapRows pack b)
  simp only [StructuralRowResolution.mapRows_comp] at eq
  exact eq

omit [DecidableEq Key] in
private theorem row_eval (ρ : α → Input n Key) (r : RowTerm α) :
    ofList (r.eval (SignedStructural.model n Key) ρ) = r.eval (Model n Key) (decode ∘ ρ) := by
  induction r with
  | var => rfl
  | empty => exact funext fun _ => propext ⟨(fun h => nomatch h), False.elim⟩
  | join a b ia ib =>
    simp only [RowTerm.eval, ← ia, ← ib]
    exact funext fun _ => propext List.mem_append

omit [DecidableEq Key] in
private theorem ty_eval (ρ : α → Input n Key) (t : TyTerm α) :
    mapRows ofList (t.eval (SignedStructural.model n Key) ρ) =
      t.eval (Model n Key) (decode ∘ ρ) := by
  induction t with
  | arrow a r b s ia ib =>
    change StructuralBase.Ty.arrow _ _ _ _ = StructuralBase.Ty.arrow _ _ _ _
    rw [ia, ib, row_eval ρ r, row_eval ρ s]
  | _ => simp only [TyTerm.eval, SignedStructural.model, Model, StructuralBase.model, mapRows] <;>
    first | rfl | congr 1 <;> assumption

private def effectAt (ρ : α → Input n Key) (r : R n Key α) : Row n Key :=
  r.eval (RowInference.signedAlgebra n Key) (fun i => (ρ i).2)

private theorem effect_eval (ρ : α → Input n Key) (r : R n Key α) :
    ofList (effectAt ρ r) = rowAt (decode ∘ ρ) r :=
  funext fun k => propext (RecursiveRows.finite_eval r (fun i => (ρ i).2) k).symm

private def rowInput (ρ : α → Input n Key) (r : RowTerm α) : Row n Key :=
  r.eval (SignedStructural.model n Key) ρ

private def test (ρ : α → Input n Key) : F n Key α → Bool
  | .top => true
  | .bot | .existsSlot _ => false
  | .and p q => test ρ p && test ρ q
  | .or p q => test ρ p || test ρ q
  | .tyLe a b => checkType (a.eval (SignedStructural.model n Key) ρ)
      (b.eval (SignedStructural.model n Key) ρ)
  | .rowLe a b => decide (rowInput ρ a ⊆ rowInput ρ b)
  | .effectLe a b => decide (effectAt ρ a ⊆ effectAt ρ b)

private theorem test_exact (ρ : α → Input n Key) (p : F n Key α) (free : locals p = 0) :
    test ρ p = true ↔ Holds (decode ∘ ρ) p := by
  induction p with
  | top | bot => simp [test, Holds, Formula.Holds]
  | existsSlot => simp [locals] at free
  | and p q ip iq =>
    simp only [locals, Nat.add_eq_zero_iff] at free
    rw [test, Bool.and_eq_true, ip ρ free.1, iq ρ free.2]
    rfl
  | or p q ip iq =>
    simp only [locals, Nat.add_eq_zero_iff] at free
    rw [test, Bool.or_eq_true, ip ρ free.1, iq ρ free.2]
    rfl
  | tyLe a b =>
    erw [test, checkType_exact, ty_eval ρ a, ty_eval ρ b]
    rfl
  | rowLe a b =>
    erw [test, subset_exact, rowInput, rowInput, row_eval ρ a, row_eval ρ b]
    rfl
  | effectLe a b =>
    erw [test, subset_exact, effect_eval ρ a, effect_eval ρ b]
    rfl

/-- Check an assignment. A remaining local needs a witness beyond this check. -/
def check (p : Formula Key (Fin n) α) (ρ : α → Input n Key) : Option Bool :=
  if locals p = 0 then some (test ρ p) else none

theorem check_exact (p : Formula Key (Fin n) α) (ρ : α → Input n Key) (answer : Bool) :
    check p ρ = some answer ↔ locals p = 0 ∧
      (answer = true ↔ p.Holds (Model n Key) (rowView n Key) (decode ∘ ρ)) := by
  by_cases h : locals p = 0
  · simp only [check, h, ↓reduceIte, Option.some.injEq, true_and]
    rw [eq_comm, Bool.eq_iff_iff]
    exact iff_congr Iff.rfl (test_exact ρ p h)
  · simp [check, h]

theorem check_none (p : Formula Key (Fin n) α) (ρ : α → Input n Key) :
    check p ρ = none ↔ locals p ≠ 0 := by
  simp [check]

end Projection

open Projection (Input decode)

/-- Test a proposed finite result. The check does not search for it. -/
def checkInstance (scheme : Scheme Key (Fin n) α) (ρ : α → Input n Key)
    (result : Input n Key) : Option Bool :=
  Projection.check scheme (extend (m := SignedStructural.model n Key) ρ result)

theorem checkInstance_exact (scheme : Scheme Key (Fin n) α) (ρ : α → Input n Key)
    (result : Input n Key) (answer : Bool) :
    checkInstance scheme ρ result = some answer ↔ Projection.locals scheme = 0 ∧
      (answer = true ↔ Instance scheme (decode ∘ ρ) (decode result)) := by
  unfold checkInstance Instance
  rw [Projection.check_exact]
  have eq : (decode ∘ extend (m := SignedStructural.model n Key) ρ result) =
      extend (m := Model n Key) (decode ∘ ρ) (decode result) := by
    funext i
    cases i <;> rfl
  erw [eq]

/-- Project the result slot as well. If propagation succeeds, decide
existence over the entire semantic domain, without constructing a result. -/
def solvable (scheme : Scheme Key (Fin n) α) (ρ : α → Input n Key) : Option Bool :=
  Projection.check (Projection.propagate (.existsSlot scheme)) ρ

theorem solvable_exact (scheme : Scheme Key (Fin n) α) (ρ : α → Input n Key) (answer : Bool) :
    solvable scheme ρ = some answer ↔
      Projection.locals (Projection.propagate (.existsSlot scheme)) = 0 ∧
      (answer = true ↔ ∃ result, Instance scheme (decode ∘ ρ) result) := by
  unfold solvable Instance
  rw [Projection.check_exact]
  exact and_congr Iff.rfl (iff_congr Iff.rfl (Projection.propagate_exact _ (decode ∘ ρ)))

/-- No assignment or typing derivation is required for this closed query. -/
theorem infer_solvable (block : Block n Key Atom [] s) (answer : Bool)
    (checked : solvable (infer (α := Empty) [] block) Empty.elim = some answer) :
    answer = true ↔ ∃ result, block.Typing [] result := by
  refine ((solvable_exact _ _ answer).mp checked).2.trans ?_
  exact exists_congr fun result =>
    infer_exact [] block _ result [] (RecursiveEffects.EnvRel.nil _ _ _ _)

/-- Safety from a successful finite check of an open block. -/
theorem check_sound (ctx : SchemeEnv Key (Fin n) α) (block : Block n Key Atom Γ s)
    (ρ : α → Input n Key) (result : Input n Key)
    (runtime : Env (Tree n Key Atom) Γ) (depth : Nat)
    (checked : checkInstance (infer ctx block) ρ result = some true)
    (inputs : EnvRel ctx (decode ∘ ρ) runtime) :
    SafePrefix (decode result) depth (eval runtime (code block)) :=
  sound ctx block _ _ runtime depth (((checkInstance_exact _ ρ result true).mp checked).2.mp rfl)
    inputs

/-- The exported value and client can both be checked without semantic
witnesses. An unused binding must pass the same existence check. -/
theorem check_bind_closed {a : Shape} {stages : Stages} {rhs : Expr n Key Atom [] a}
    {scheme : Scheme Key (Fin n) Empty}
    (exported : generalize [] stages rhs = some scheme)
    (body : Block n Key Atom [a] s) (result : Input n Key) (depth : Nat)
    (inhabited : solvable scheme Empty.elim = some true)
    (client : checkInstance (infer [scheme] body) Empty.elim result = some true) :
    SafePrefix (decode result) depth (eval Env.nil (code (.bind stages rhs body))) := by
  have ok := ((solvable_exact scheme _ true).mp inhabited).2.mp rfl
  have use := ((checkInstance_exact _ _ result true).mp client).2.mp rfl
  have eq : (decode (n := n) (Key := Key) ∘ (Empty.elim : Empty → Input n Key)) =
      Empty.elim := funext fun i => nomatch i
  erw [eq] at ok use
  exact sound_bind_closed exported body _ depth ok use

namespace Projection

open InfiniteRowHygiene (Included)
open RecursiveRows (ofList)

-- Compute on the finite assignment directly. In particular, a signed
-- weight is not expanded into a chain of unit shifts.
private def assigned (ρ : α → Input n Key) (a : R n Key (Option α)) : Row n Key :=
  effectAt ρ (fill .empty a)

private theorem assigned_exact (ρ : α → Input n Key) (a : R n Key (Option α))
    (ind : independent a) (x : CoreComp n Key) :
    RecursiveRows.ofList (assigned ρ a) = rowAt (bindSlot (decode ∘ ρ) x) a :=
  (effect_eval ρ _).trans (independent_eval a ind _ x)

-- Follow a single use of the result row backwards. Requirements
-- rejected by a residual are detected by the final check.
private def demand (ρ : α → Input n Key) (w : Row n Key) :
    R n Key (Option α) → Option (Row n Key)
  | .var none => some w
  | .protect i p a => demand ρ (w.map (release i p)) a
  | .release i p a => demand ρ (w.map (protect i p)) a
  | .residual _ a => demand ρ w a
  | .union a b =>
    if independent a then demand ρ (w.filter fun o => !decide (o ∈ assigned ρ a)) b
    else if independent b then demand ρ (w.filter fun o => !decide (o ∈ assigned ρ b)) a
    else none
  | _ => some []
termination_by structural r => r

private abbrev Covered (ρ : α → Input n Key) (w : Row n Key) (r : R n Key (Option α))
    (x : CoreComp n Key) :=
  ∀ o ∈ w, rowAt (bindSlot (decode ∘ ρ) x) r o

private theorem without_sibling (ρ : α → Input n Key) (w : Row n Key)
    (a b : R n Key (Option α)) (ind : independent a) (x : CoreComp n Key) :
    Covered ρ w (.union a b) x ↔
    Covered ρ (w.filter fun o => !decide (o ∈ assigned ρ a)) b x := by
  have eq := assigned_exact ρ a ind x
  constructor
  · intro h o m
    obtain ⟨mem, absent⟩ := List.mem_filter.mp m
    exact (h o mem).resolve_left (fun e => by
      have found : o ∈ assigned ρ a := (congrFun eq o).to_iff.mpr e
      simp [found] at absent)
  · intro h o m
    by_cases found : o ∈ assigned ρ a
    · exact .inl ((congrFun eq o).to_iff.mp found)
    · exact .inr (h o (List.mem_filter.mpr ⟨m, by simp [found]⟩))

private theorem demand_exact (ρ : α → Input n Key) (w : Row n Key)
    (r : R n Key (Option α)) (v : Row n Key) (computed : demand ρ w r = some v)
    (x : CoreComp n Key) (ok : Covered ρ w r x) :
    Included (RecursiveRows.ofList v) x.2 ∧
    ∀ y : CoreComp n Key, Included (RecursiveRows.ofList v) y.2 → Covered ρ w r y := by
  induction r generalizing w with
  | var i =>
    cases i with
    | none =>
      simp only [demand, Option.some.injEq] at computed
      subst v
      exact ⟨ok, fun _ h => h⟩
    | some =>
      simp only [demand, Option.some.injEq] at computed
      subst v
      exact ⟨(fun _ h => nomatch h), fun _ _ => ok⟩
  | head | empty =>
    simp only [demand, Option.some.injEq] at computed
    subst v
    exact ⟨(fun _ h => nomatch h), fun _ _ => ok⟩
  | residual ks a ih =>
    obtain ⟨lo, restore⟩ := ih w computed (fun o m => (ok o m).1)
    exact ⟨lo, fun y h o m => ⟨restore y h o m, (ok o m).2⟩⟩
  | protect i p a ih =>
    have h : Covered ρ (w.map (release i p)) a x := by
      intro o m
      obtain ⟨t, mem, rfl⟩ := List.mem_map.mp m
      obtain ⟨u, source, rfl⟩ := ok t mem
      simpa only [release_protect] using source
    obtain ⟨lo, restore⟩ := ih _ computed h
    exact ⟨lo, fun y incl o m =>
      ⟨_, restore y incl _ (List.mem_map.mpr ⟨o, m, rfl⟩), protect_release i p o⟩⟩
  | release i p a ih =>
    have h : Covered ρ (w.map (protect i p)) a x := by
      intro o m
      obtain ⟨t, mem, rfl⟩ := List.mem_map.mp m
      obtain ⟨u, source, rfl⟩ := ok t mem
      simpa only [protect_release] using source
    obtain ⟨lo, restore⟩ := ih _ computed h
    exact ⟨lo, fun y incl o m =>
      ⟨_, restore y incl _ (List.mem_map.mpr ⟨o, m, rfl⟩), release_protect i p o⟩⟩
  | union a b ia ib =>
    simp only [demand] at computed
    split at computed
    · rename_i ha
      have e := without_sibling ρ w a b ha
      obtain ⟨lo, restore⟩ := ib _ computed ((e x).mp ok)
      exact ⟨lo, fun y h => (e y).mpr (restore y h)⟩
    split at computed
    · rename_i hb
      have e := without_sibling ρ w b a hb
      obtain ⟨lo, restore⟩ := ia _ computed ((e x).mp (fun o m => (ok o m).symm))
      exact ⟨lo, fun y h o m => ((e y).mpr (restore y h) o m).symm⟩
    contradiction

-- A result bound keeps its value syntax and the evaluated effect row.
-- Nested arrows still refer to the same outer assignment.
private structure ResultBound (n : Nat) (Key α : Type) where
  ty : TyTerm α := .bottom
  row : Row n Key := []

private def ResultBound.input (b : ResultBound n Key α) (ρ : α → Input n Key) : Input n Key :=
  (b.ty.eval (SignedStructural.model n Key) ρ, b.row)

private def ResultBound.atEnv (b : ResultBound n Key α) (ρ : α → Input n Key) : CoreComp n Key :=
  (b.ty.eval (Model n Key) (decode ∘ ρ), ofList b.row)

omit [DecidableEq Key] in
private theorem ResultBound.decode_input (b : ResultBound n Key α) (ρ : α → Input n Key) :
    decode (b.input ρ) = b.atEnv ρ :=
  Prod.ext (ty_eval ρ b.ty) rfl

private def ResultBound.join (a b : ResultBound n Key α) : ResultBound n Key α :=
  ⟨unionTy a.ty b.ty, a.row ++ b.row⟩

omit [DecidableEq Key] in
private theorem ResultBound.join_exact (a b : ResultBound n Key α) (ρ : α → Input n Key)
    (x : CoreComp n Key) :
    Le ((a.join b).atEnv ρ) x ↔ Le (a.atEnv ρ) x ∧ Le (b.atEnv ρ) x := by
  have types := unionTy_exact a.ty b.ty (decode ∘ ρ) x.1
  exact ⟨fun h => ⟨⟨(types.mp h.1).1, fun o m => h.2 o (List.mem_append_left _ m)⟩,
      ⟨(types.mp h.1).2, fun o m => h.2 o (List.mem_append_right _ m)⟩⟩,
    fun h => ⟨types.mpr ⟨h.1.1, h.2.1⟩,
      fun o m => (List.mem_append.mp m).elim (h.1.2 o) (h.2.2 o)⟩⟩

-- The finite-assignment form of Plan. Any point between the collected
-- lower bound and an actual solution still satisfies this obligation.
private structure AtPlan (ρ : α → Input n Key) (p : F n Key (Option α)) where
  lower : ResultBound n Key α
  tighten : ∀ x, Holds (bindSlot (decode ∘ ρ) x) p →
    Le (lower.atEnv ρ) x ∧ ∀ d : ResultBound n Key α,
      Le (lower.atEnv ρ) (d.atEnv ρ) → Le (d.atEnv ρ) x →
      Holds (bindSlot (decode ∘ ρ) (d.atEnv ρ)) p

private def AtPlan.join {ρ : α → Input n Key} {p q : F n Key (Option α)}
    (a : AtPlan ρ p) (b : AtPlan ρ q) : AtPlan ρ (.and p q) where
  lower := a.lower.join b.lower
  tighten x e := by
    obtain ⟨ha, ea⟩ := a.tighten x e.1
    obtain ⟨hb, eb⟩ := b.tighten x e.2
    refine ⟨(ResultBound.join_exact _ _ _ _).mpr ⟨ha, hb⟩, fun d h lo => ?_⟩
    obtain ⟨da, db⟩ := (ResultBound.join_exact _ _ _ _).mp h
    exact ⟨ea d da lo, eb d db lo⟩

-- Reuse the symbolic type plan. Assignment of the result row cannot
-- change the type atom here. Rows of outer variables are retained.
private def typeAt (ρ : α → Input n Key) (a b : TyTerm (Option α))
    (ha : rowIndependentTy a) (hb : rowIndependentTy b)
    (u : Plan (n := n) (Key := Key) (.tyLe a b)) : AtPlan ρ (.tyLe a b) where
  lower := ⟨u.lower.ty, effectAt ρ u.lower.row⟩
  tighten x h := by
    obtain ⟨lo, check⟩ := u.forward _ x h
    have eq : ResultBound.atEnv ⟨u.lower.ty, effectAt ρ u.lower.row⟩ ρ =
        u.lower.eval (decode ∘ ρ) := Prod.ext rfl (effect_eval ρ _)
    rw [eq]
    refine ⟨lo, fun d hd le => ?_⟩
    let t : Bound n Key α := ⟨d.ty, u.lower.row⟩
    have e := u.backward _ t ⟨hd.1, fun _ m => m⟩ (check t ⟨le.1, lo.2⟩)
    have l := rowIndependentTy_eval a ha (decode ∘ ρ) (t.eval (decode ∘ ρ)) (ofList d.row)
    have r := rowIndependentTy_eval b hb (decode ∘ ρ) (t.eval (decode ∘ ρ)) (ofList d.row)
    have eq := congr (congrArg (Model n Key).subTy l) r
    exact eq.to_iff.mpr e

private def effectAtPlan (ρ : α → Input n Key) (l r : R n Key (Option α)) :
    Option (AtPlan ρ (.effectLe l r)) :=
  if fixed : independent r then some {
    lower := {}
    tighten := fun x h => by
      refine ⟨⟨.bottom _, (fun _ m => nomatch m)⟩, fun d _ le o m => ?_⟩
      have eq := (assigned_exact ρ r fixed x).symm.trans (assigned_exact ρ r fixed (d.atEnv ρ))
      exact (congrFun eq o).to_iff.mp (h o (row_mono l _ _ _ le.2 o m))
  }
  else if fixed : independent l then
    match found : demand ρ (assigned ρ l) r with
    | none => none
    | some v => some {
        lower := { row := v }
        tighten := fun x h => by
          have ok : Covered ρ (assigned ρ l) r x :=
            fun o m => h o ((congrFun (assigned_exact ρ l fixed x) o).to_iff.mp m)
          obtain ⟨lo, fillRow⟩ := demand_exact ρ _ r v found x ok
          exact ⟨⟨.bottom _, lo⟩, fun d hd _ o m =>
            fillRow _ hd.2 o ((congrFun (assigned_exact ρ l fixed (d.atEnv ρ)) o).to_iff.mpr m)⟩
      }
  else match l with
    | .union a b => do
      let p ← effectAtPlan ρ a r
      let q ← effectAtPlan ρ b r
      let u := p.join q
      return {
        lower := u.lower
        tighten := fun x h => by
          obtain ⟨lo, t⟩ := u.tighten x ⟨fun o m => h o (.inl m), fun o m => h o (.inr m)⟩
          exact ⟨lo, fun d hd le o m =>
            m.elim ((t d hd le).1 o) ((t d hd le).2 o)⟩
      }
    | source => match r with
      | .var none => if h : belowSlot source then some {
          lower := {}
          tighten := fun _ _ => ⟨⟨.bottom _, (fun _ m => nomatch m)⟩,
            fun _ _ _ => belowSlot_exact _ h _ _⟩
        } else none
      | _ => none
termination_by structural l

private def atomAt (ρ : α → Input n Key) :
    (p : F n Key (Option α)) → Option (AtPlan ρ p)
  | .tyLe a b =>
    if h : rowIndependentTy a && rowIndependentTy b then
      let ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      (atomPlan (n := n) (Key := Key) (.tyLe a b)).map (typeAt ρ a b ha hb)
    else none
  | .effectLe l r => effectAtPlan ρ l r
  | .rowLe a b => do
    let u ← effectAtPlan ρ (RowInference.fromCoreRow a) (RowInference.fromCoreRow b)
    return {
      lower := u.lower
      tighten := fun x h => by
        obtain ⟨lo, t⟩ := u.tighten x ((coreRow_exact a b _).mpr h)
        exact ⟨lo, fun d hd le => (coreRow_exact a b _).mp (t d hd le)⟩
    }
  | .top => some {
      lower := {}
      tighten := fun _ _ => ⟨⟨.bottom _, (fun _ m => nomatch m)⟩, fun _ _ _ => trivial⟩ }
  | .bot => some { lower := {}, tighten := fun _ h => False.elim h }
  | _ => none

private def collectAt (ρ : α → Input n Key) {β : Type} (p : F n Key β) :
    (h : β = Option α) → Option (AtPlan ρ (h ▸ p)) :=
  match p with
  | .and a b => fun h => do
    let x ← collectAt ρ a h
    let y ← collectAt ρ b h
    return (by subst β; exact x.join y)
  | q => fun h => by subst β; exact atomAt ρ q
termination_by structural p

/-- When the lower bounds determine a candidate, check it against all
constraints. Some none means unsatisfiable. None means undecided. -/
def solveResult (scheme : Scheme Key (Fin n) α) (ρ : α → Input n Key) :
    Option (Option (Input n Key)) := do
  let plan ← collectAt ρ scheme rfl
  let result := plan.lower.input ρ
  let ok ← checkInstance scheme ρ result
  return if ok then some result else none

/-- The constructed finite result, when present, lies below every
semantic solution, including those with infinite rows. A negative
answer rules out all such solutions as well. -/
theorem solveResult_exact (scheme : Scheme Key (Fin n) α) (ρ : α → Input n Key)
    (answer : Option (Input n Key)) (solved : solveResult scheme ρ = some answer) :
    match answer with
    | none => ¬ ∃ c, Instance scheme (decode ∘ ρ) c
    | some result => Instance scheme (decode ∘ ρ) (decode result) ∧
        ∀ c, Instance scheme (decode ∘ ρ) c → Comp.le (Model n Key) (decode result) c := by
  unfold solveResult at solved
  cases e : collectAt ρ scheme rfl with
  | none => simp [e] at solved
  | some plan =>
    have lower (c : CoreComp n Key) (h : Instance scheme (decode ∘ ρ) c) :
        Instance scheme (decode ∘ ρ) (decode (plan.lower.input ρ)) ∧
          Le (decode (plan.lower.input ρ)) c := by
      unfold Instance at h ⊢
      obtain ⟨lo, t⟩ := plan.tighten c h
      erw [ResultBound.decode_input]
      exact ⟨t _ ⟨.refl _, fun _ m => m⟩ lo, lo⟩
    cases checked : checkInstance scheme ρ (plan.lower.input ρ) with
    | none => simp [e, checked] at solved
    | some ok =>
      have correct := ((checkInstance_exact scheme ρ _ ok).mp checked).2
      cases ok with
      | false =>
        simp [e, checked] at solved
        subst answer
        rintro ⟨c, h⟩
        exact Bool.false_ne_true (correct.mpr (lower c h).1)
      | true =>
        simp [e, checked] at solved
        subst answer
        exact ⟨correct.mp rfl, fun c h => (lower c h).2⟩

/-- Request a witness only. Use solveResult to distinguish a negative
answer from an unresolved constraint. -/
def leastResult (scheme : Scheme Key (Fin n) α) (ρ : α → Input n Key) : Option (Input n Key) :=
  (solveResult scheme ρ).join

theorem leastResult_sound (scheme : Scheme Key (Fin n) α) (ρ : α → Input n Key)
    (result : Input n Key) (solved : leastResult scheme ρ = some result) :
    Instance scheme (decode ∘ ρ) (decode result) ∧
      ∀ c, Instance scheme (decode ∘ ρ) c → Comp.le (Model n Key) (decode result) c := by
  unfold leastResult at solved
  cases e : solveResult scheme ρ with
  | none => simp [e] at solved
  | some answer =>
    rw [e] at solved
    have eq : answer = some result := solved
    exact solveResult_exact scheme ρ (some result) (e.trans (congrArg some eq))

end Projection

/-- A successful run now supplies both the result and the proof that
every finite observation respects it. There is no proposed result type. -/
theorem leastResult_closed {block : Block n Key Atom [] s} {result : Input n Key}
    (solved : Projection.leastResult (infer (α := Empty) [] block) Empty.elim = some result) :
    block.Typing [] (decode result) ∧
    (∀ depth, SafePrefix (decode result) depth (eval Env.nil (code block))) ∧
      ∀ c, block.Typing [] c → Comp.le (Model n Key) (decode result) c := by
  obtain ⟨ok, lower⟩ := Projection.leastResult_sound _ _ result solved
  exact ⟨(infer_exact [] block _ _ [] (RecursiveEffects.EnvRel.nil _ _ _ _)).mp ok,
    fun depth => sound [] block _ _ Env.nil depth ok
      ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩,
    fun c h => lower c ((infer_exact [] block _ c [] (RecursiveEffects.EnvRel.nil _ _ _ _)).mpr h)⟩

/-- A solved open block has a least typing compatible with the shared
outer assignment, or no typing at all. The environment relates lookups,
independently of any particular runtime values. -/
theorem solveResult_infer (ctx : SchemeEnv Key (Fin n) α) (block : Block n Key Atom Γ s)
    (ρ : α → Input n Key) (bs : List (CoreBinding n Key))
    (related : RecursiveEffects.EnvRel (Model n Key) (rowView n Key) (signatures n Key)
      (decode ∘ ρ) ctx bs)
    (answer : Option (Input n Key))
    (solved : Projection.solveResult (infer ctx block) ρ = some answer) :
    match answer with
    | none => ¬ ∃ c, block.Typing bs c
    | some result => block.Typing bs (decode result) ∧
        ∀ c, block.Typing bs c → Comp.le (Model n Key) (decode result) c := by
  have exactAt := Projection.solveResult_exact _ _ _ solved
  have agrees := fun c => infer_exact ctx block _ c bs related
  cases answer with
  | none =>
    rintro ⟨c, h⟩
    exact exactAt ⟨c, (agrees c).mpr h⟩
  | some result =>
    exact ⟨(agrees _).mp exactAt.1, fun c h => exactAt.2 c ((agrees c).mpr h)⟩

/-- An independently generalized definition and a client with a
constructed result yield a least solution for their entire block.
Both stages use the same assignment for all captured variables. -/
theorem leastResult_bind {a : Shape} {ctx : SchemeEnv Key (Fin n) α}
    {stages : Stages} {rhs : Expr n Key Atom Γ a} {scheme : Scheme Key (Fin n) α}
    (exported : generalize ctx stages rhs = some scheme)
    (body : Block n Key Atom (a :: Γ) s) (ρ : α → Input n Key) (result : Input n Key)
    (runtime : Env (Tree n Key Atom) Γ)
    (inputs : EnvRel ctx (decode ∘ ρ) runtime)
    (inhabited : solvable scheme ρ = some true)
    (solved : Projection.leastResult (infer (scheme :: ctx) body) ρ = some result) :
    Instance (infer ctx (.bind stages rhs body)) (decode ∘ ρ) (decode result) ∧
    (∀ depth, SafePrefix (decode result) depth (eval runtime (code (.bind stages rhs body)))) ∧
    ∀ c, Instance (infer ctx (.bind stages rhs body)) (decode ∘ ρ) c →
      Comp.le (Model n Key) (decode result) c := by
  have witness := ((solvable_exact scheme ρ true).mp inhabited).2.mp rfl
  obtain ⟨client, least⟩ := Projection.leastResult_sound _ _ _ solved
  have safe := fun depth =>
    sound_bind exported body _ _ runtime depth witness client inputs
  obtain ⟨bs, related, _⟩ := inputs
  have agrees := fun c => infer_bind_exact exported body _ c bs related
  exact ⟨(agrees _).mpr ⟨witness, client⟩, safe, fun c h => least c ((agrees c).mp h).2⟩

-- The same arrow result does not justify crossing a default or a body.
example : nonexpansive (.apply (.head [true, true]) (.head []))
    (.app (.var 0) (.lit .unit) : RecursiveEffects.Expr Nat Nat (Fin 1)) = true := rfl
example : nonexpansive (.apply (.head [false, true]) (.head []))
    (.app (.var 0) (.lit .unit) : RecursiveEffects.Expr Nat Nat (Fin 1)) = false := rfl
example : nonexpansive (.apply (.head [true]) (.head []))
    (.app (.var 0) (.var 0) : RecursiveEffects.Expr Nat Nat (Fin 1)) = false := rfl
example : nonexpansive (.apply (.head [true, true]) (.head []))
    (.app (.var 0) (.request 0 (.lit .unit)) : RecursiveEffects.Expr Nat Nat (Fin 1)) = false := rfl

example : nonexpansive (.apply (.head [true, true]) (.apply (.head [true, true]) (.head [])))
    (.app (.var 0) (.app (.var 0) (.lit .unit)) : RecursiveEffects.Expr Nat Nat (Fin 1)) = true := rfl
example : nonexpansive (.apply (.head [true, true]) (.apply (.head [true]) (.head [])))
    (.app (.var 0) (.app (.var 1) (.var 1)) : RecursiveEffects.Expr Nat Nat (Fin 1)) = false := rfl

-- A single saved (λ _ y => y) unit admits every identity instance,
-- including an arbitrary signed row on the remaining argument.
example (t : Comp (Model n Key)) :
    Instance (template (n := n) (Key := Key) []
      (.app (.lam (.lam (.var 0))) (.lit .unit))) (α := Empty) Empty.elim
      (Comp.pure (Model n Key) (Comp.arrow (Model n Key) t t)) := by
  let unit : Comp (Model n Key) := Comp.pure (Model n Key) (.base .unit)
  let result := Comp.pure (Model n Key) (Comp.arrow (Model n Key) t t)
  have refl (a : Comp (Model n Key)) : Comp.le (Model n Key) a a :=
    ⟨.refl _, fun _ h => h⟩
  simp only [Instance, template, Formula.Holds]
  refine ⟨?_, fun _ h => h⟩
  apply (RecursiveEffects.generate_models_iff_typing (Model n Key) (rowView n Key)
    (signatures n Key) _ _ _ [] _ _ (RecursiveEffects.EnvRel.nil _ _ _ _) (fun _ => rfl)).mpr
  apply RecursiveEffects.Typing.app (a := unit) (b := result) (ef := (Model n Key).empty)
  · apply RecursiveEffects.Typing.lam (a := unit) (b := result)
    · apply RecursiveEffects.Typing.lam (a := t) (b := t)
      · exact .var rfl (.mono (refl t))
      · exact refl result
    · exact refl _
  · exact .lit (refl unit)
  · exact ⟨.refl _, fun _ h => h.elim id id⟩

-- Check the actual generated scheme. Five existential slots (payload,
-- boundary, action and both arms) disappear. A protected operation must
-- still be admitted in the result at precisely its signed weight.
private def caught (key : Key) (b : Boundary n Key) : Expr n Key Unit [] .atom :=
  .handler key .atom (.boundary b (.request key (.lit ()))) (.var .here) (.var .here)

private theorem closed_exact (e : Expr n Key Atom [] s) (c : CoreComp n Key) :
    Instance (infer (α := Empty) [] (.last e)) Empty.elim c ↔ CoreTyping [] (erase e) c := by
  exact infer_exact [] (.last e) Empty.elim c [] (RecursiveEffects.EnvRel.nil _ _ _ _)

-- Check the executable pass independently of the semantic equivalences.
#guard Projection.locals
  (infer (α := Empty) [] (.last (caught (n := 1) 0 (.protect 0 allowNone)))) == 0

-- Store the partial once. One argument requests an operation, the other is pure.
private def bothUses (first : Expr 1 Nat Unit [.arrow .atom .atom] .atom) :
    Block 1 Nat Unit [] .atom :=
  .bind (.apply (.head [true, true]) (.head []))
    (.app (.lam (.pure .atom) (.lam (.pure .atom) (.var .here))) (.lit ()))
    (.last (.fst (.pair (.app (.var .here) first) (.app (.var .here) (.lit ())))))

#guard Projection.locals (infer (α := Empty) [] (bothUses (.request 0 (.lit ())))) == 0

private def pureUnit (block : Block n Nat Unit [] .atom) : Option Bool :=
  match specialize (infer (α := Empty) [] block) (.pure (.base .unit)) with
  | .top => some true
  | .bot => some false
  | _ => none

#guard pureUnit (bothUses (.request 0 (.lit ()))) == some false
#guard pureUnit (bothUses (.lit ())) == some true
#guard pureUnit (.last (caught (n := 1) 0 (.protect 0 allowAll))) == some true
#guard pureUnit (.last (caught (n := 1) 0 (.protect 0 allowNone))) == some false
#guard pureUnit (.last (caught (n := 1) 0 (.release 0 allowNone))) == some false

-- Infer the partial before seeing any client. The same exported
-- scheme serves both a pure and an effectful argument.
private def partialScheme (flags : List Bool) : Option (Scheme Nat (Fin 1) Empty) :=
  generalize (Γ := []) [] (.apply (.head flags) (.head []))
    (.app (.lam (.pure .atom) (.lam (.pure .atom) (.var .here))) (.lit ()))

private def separateUses (first : Expr 1 Nat Unit [.arrow .atom .atom] .atom) : Option Bool :=
  match partialScheme [true, true] with
  | none => none
  | some scheme =>
    let client := infer [scheme] (.last
      (.fst (.pair (.app (.var .here) first) (.app (.var .here) (.lit ())))))
    match specialize client (.pure (.base .unit)) with
    | .top => some true
    | .bot => some false
    | _ => none

#guard (partialScheme [true]).isNone
#guard match partialScheme [true, true] with
  | none => false
  | some scheme =>
    match specialize scheme (.pure (.arrow (.base .unit) .empty (.base .unit) .empty)) with
    | .top => true
    | _ => false
#guard separateUses (.request 0 (.lit ())) == some false
#guard separateUses (.lit ()) == some true

-- Execute on finite signed rows, including a wrong boundary and a
-- duplicated occurrence. The finite result is tested after projection.
#guard checkInstance (infer (α := Empty) [] (.last (caught (n := 1) 0 (.protect 0 allowNone))))
  Empty.elim (.base .unit, [protect 0 allowNone (raw 0)]) == some true
#guard checkInstance (infer (α := Empty) [] (.last (caught (n := 1) 0 (.protect 0 allowNone))))
  Empty.elim (.base .unit, [raw 0]) == some false
#guard checkInstance (infer (α := Empty) [] (.last (caught (n := 1) 0 (.release 0 allowNone))))
  Empty.elim (.base .unit, [release 0 allowNone (raw 0)]) == some true
#guard checkInstance (infer (α := Empty) [] (bothUses (.request 0 (.lit ()))))
  Empty.elim (.base .unit, [raw 0, raw 0]) == some true
#guard checkInstance (infer (α := Empty) [] (bothUses (.request 0 (.lit ()))))
  Empty.elim (.base .unit, []) == some false

#guard solvable (infer (α := Empty) [] (bothUses (.request 0 (.lit ())))) Empty.elim == some true
#guard match partialScheme [true, true] with
  | none => false
  | some scheme => solvable scheme Empty.elim == some true
#guard solvable (n := 1) (Key := Nat) (α := Empty)
  (.and (.effectLe (.head 0) (.var none)) (.effectLe (.var none) .empty)) Empty.elim == some false

-- The inferred result needs no ascription. In particular the row is
-- sufficient for the request and does not include a second, raw path.
#guard match Projection.leastResult (infer (α := Empty) []
    (.last (caught (n := 1) 0 (.protect 0 allowNone)))) Empty.elim with
  | none => false
  | some result => (fun r : Row 1 Nat => r == [protect 0 allowNone (raw 0)]) result.2
#guard match Projection.leastResult (infer (α := Empty) []
    (bothUses (.request 0 (.lit ())))) Empty.elim with
  | none => false
  | some result => (fun r : Row 1 Nat => r == [raw 0]) result.2
#guard solvable (n := 1) (Key := Nat) (α := Unit)
  (.effectLe (.head 0) (.union (.var (some ())) (.var none))) (fun _ => (.top, [])) == none

-- Unlike symbolic elimination of the result above, the assigned
-- calculation knows precisely which signed occurrences the sibling covers.
private def demandedRow (p : Scheme Nat (Fin 2) Unit) (shared : Row 2 Nat) :
    Option (Option (Row 2 Nat)) :=
  (Projection.solveResult p (fun _ => (.base .unit, shared))).map (·.map Prod.snd)

private def shareResult : Scheme Nat (Fin 2) Unit :=
  .effectLe (.head 0) (.union (.var (some ())) (.var none))

#guard demandedRow shareResult [] == some (some [raw 0])
#guard demandedRow shareResult [raw 0, raw 0] == some (some [])
#guard demandedRow shareResult [protect 0 allowNone (raw 0)] == some (some [raw 0])
#guard demandedRow (.and shareResult (.effectLe (.var none) .empty)) [] == some none
#guard demandedRow (.and shareResult (.effectLe (.var none) .empty)) [raw 0] == some (some [])

-- Reverse the union and require two signed origins. The first one
-- has to pass through the inverse protection on the same coordinate.
private def maskedSibling : Scheme Nat (Fin 2) Unit :=
  .and (.effectLe (.head 0) (.union (.protect 0 allowNone (.var none)) (.var (some ()))))
    (.effectLe (.head 1) (.release 1 allowNone (.var none)))

#guard demandedRow maskedSibling [raw 0] == some (some [protect 1 allowNone (raw 1)])
#guard demandedRow maskedSibling [raw 1] ==
  some (some [release 0 allowNone (raw 0), protect 1 allowNone (raw 1)])
#guard demandedRow (.and maskedSibling
  (.effectLe (.var none) (.union (.release 1 allowNone (.head 0))
    (.protect 1 allowNone (.head 1))))) [] == some none
#guard demandedRow (.effectLe (.head 0)
  (.union (.var (some ())) (.residual [0] (.var none)))) [] == some none
#guard demandedRow (.effectLe (.head 0)
  (.union (.var (some ())) (.residual [0] (.var none)))) [raw 0] == some (some [])
#guard demandedRow (.effectLe (.var (some ()))
  (.union (.var none) (.protect 0 allowNone (.var none)))) [raw 0] == none

-- The exported partial and its client need no proposed result.
#guard match partialScheme [true, true] with
  | none => false
  | some scheme =>
    let first : Expr 1 Nat Unit [.arrow .atom .atom] .atom := .request 0 (.lit ())
    let client := infer [scheme] (.last
      (.fst (.pair (.app (.var .here) first) (.app (.var .here) (.lit ())))))
    match Projection.leastResult client Empty.elim with
    | none => false
    | some result => (fun r : Row 1 Nat => r == [raw 0]) result.2

-- Raw record tails need extensional equality even when the structural
-- record rule cannot apply. Nested rows still distinguish different keys.
private def rawTail (r : Row 1 Nat) : Input 1 Nat :=
  (.record 0 .top (.arrow .top r .top r), [])

#guard Projection.check (n := 1) (Key := Nat) (.tyLe (.var true) (.var false))
  (fun i => rawTail (if i then [raw 0, raw 1] else [raw 1, raw 0, raw 0])) == some true
#guard Projection.check (n := 1) (Key := Nat) (.tyLe (.var true) (.var false))
  (fun i => rawTail (if i then [raw 0] else [raw 1])) == some false

-- Both the positive and negative examples require eliminating the same
-- local slot. A residual on the right contributes a non-capture test.
private def rowTest (l : RowInference.RowExpr Nat (Fin 2) (Option Empty))
    (r t : RowInference.RowExpr Nat (Fin 2) (Option Empty)) : Option Bool :=
  match Projection.propagate (n := 2) (α := Empty)
      (.existsSlot (.and (.effectLe l r) (.effectLe (.var none) t))) with
  | .top => some true
  | .bot => some false
  | _ => none

#guard rowTest (.head 0) (.protect 0 allowNone (.var none))
  (.release 0 allowNone (.head 0)) == some true
#guard rowTest (.head 0) (.release 0 allowNone (.var none))
  (.protect 1 allowNone (.head 0)) == some false
#guard rowTest (.head 0) (.protect 0 allowNone (.residual [0] (.var none)))
  (.release 0 allowNone (.head 0)) == some true
#guard rowTest (.head 0) (.residual [0] (.protect 0 allowNone (.var none)))
  (.release 0 allowNone (.head 0)) == some false
#guard rowTest (.head 0) (.union (.protect 0 allowNone (.head 0)) (.var none)) .empty == some false
#guard rowTest (.head 0) (.union (.var none) (.residual [0] (.head 0))) .empty == some false
#guard rowTest (.head 0) (.union (.var none)
  (.residual [0] (.release 0 allowNone (.protect 0 allowNone (.head 0))))) .empty == some false
#guard rowTest (.protect 0 allowNone (.head 0))
  (.union (.var none) (.residual [0] (.protect 0 allowNone (.head 0)))) .empty == some true
#guard rowTest (.union (.residual [0] (.var none)) (.head 0))
  (.var none) .empty == some false

-- With an open lower bound, the projected check remains symbolic.
#guard Projection.locals (Projection.propagate (n := 2) (Key := Nat) (α := Bool)
  (.existsSlot (.and (.tyLe (.var none) (.var none))
    (.and (.effectLe (.var (some true)) (.union (.head 0) (.protect 0 allowNone (.var none))))
          (.effectLe (.var none) (.var (some false))))))) == 0
#guard Projection.locals (Projection.propagate (n := 2) (Key := Nat) (α := Bool)
  (.existsSlot (.effectLe (.head 0) (.union (.var (some true)) (.var none))))) == 1

-- The unknown sibling can supply the head. With an empty sibling,
-- both upper bounds on x must support the request.
private def withSibling (scope : Fin 2) : Scheme Nat (Fin 2) Empty :=
  Projection.propagate (.existsSlot (.and
    (.effectLe (.var none) (.release 0 allowNone (.head 0)))
    (.and (.tyLe (.base .unit) (.var none)) (.and
      (.effectLe (.head 0) (.union (.protect 0 allowNone (.var none)) (.var (some none))))
      (.effectLe (.var none) (.release scope allowNone (.head 0)))))))

#guard Projection.locals (withSibling 1) == 0
#guard match specialize (withSibling 0) (.pure .top) with | .top => true | _ => false
#guard match specialize (withSibling 1) (.pure .top) with | .bot => true | _ => false

-- The two branches here could use incompatible witnesses for x.
#guard Projection.locals (Projection.propagate (n := 2) (Key := Nat) (α := Empty)
  (.existsSlot (.and
    (.effectLe (.head 0)
      (.union (.protect 0 allowNone (.var none)) (.release 0 allowNone (.var none))))
    (.and (.effectLe (.var none) (.protect 0 allowNone (.head 0)))
      (.effectLe (.var none) (.release 0 allowNone (.head 0))))))) == 1

private def roundTrip (enter leave : Fin 2) : Block 2 Nat Unit [] .atom :=
  .last (.handler 0 .atom (.boundary (.release leave allowNone)
    (.boundary (.protect enter allowNone) (.request 0 (.lit ())))) (.var .here) (.var .here))

#guard pureUnit (roundTrip 0 0) == some true
#guard pureUnit (roundTrip 0 1) == some false

example (key : Key) (scope : Fin n) (permit : Permission Key) (r : RecursiveRows.SetRow n Key) :
    Instance (infer (α := Empty) [] (.last (caught key (.protect scope permit)))) Empty.elim
      (.base .unit, r) ↔ (permit key = false → r (protect scope permit (raw key))) := by
  constructor
  · intro instanceOk blocked
    have inputs : EnvRel (n := n) (Key := Key) (Atom := Unit) [] (α := Empty) Empty.elim Env.nil :=
      ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩
    have valid := sound (α := Empty) [] (.last (caught key (.protect scope permit))) Empty.elim
      (.base .unit, r) Env.nil 1 instanceOk inputs
    have outside := protected_not_capturable [key] scope permit (raw key) blocked rfl
    simp only [caught, code, eval, Computation.bind, Computation.mapRequests,
      Boundary.transform, Computation.shallowHandle, ite_eq_right outside, SafePrefix] at valid
    exact valid.1
  · intro bound
    let unit := Comp.pure (Model n Key) (.base .unit)
    let rawInput : CoreComp n Key := (.base .unit, fun k => k = raw key)
    let action : CoreComp n Key := (.base .unit, fun k => k = protect scope permit (raw key))
    refine (closed_exact (caught key (.protect scope permit)) (.base .unit, r)).mpr ?_
    simp only [caught, erase, OperationalCorrespondence.varIndex]
    apply RecursiveEffects.Typing.handler (input := action) (returned := unit) (operated := unit)
    · apply RecursiveEffects.Typing.boundary (input := rawInput)
      · apply RecursiveEffects.Typing.request (er := (Model n Key).empty)
        · exact .lit ⟨.refl _, fun _ h => h⟩
        · exact .refl _
        · exact fun _ e => e.elim False.elim (fun h => h.elim id False.elim)
      · exact .refl _
      · rintro k ⟨old, eq, rfl⟩
        change old = raw key at eq
        rw [eq]
        rfl
    · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
    · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
    · exact .unionElim (.refl _) (.refl _)
    · rintro k (⟨eq, outside⟩ | bad | bad) <;> try exact False.elim bad
      change k = protect scope permit (raw key) at eq
      subst k
      cases allowed : permit key with
      | false => exact bound allowed
      | true =>
        apply False.elim
        apply outside
        exact ⟨by simp [signatures, raw], fun i => by simp [protect, shift, raw, allowed]⟩

/-- The resolved definition from Y2
`tests/yulang/regressions/runtime/error_auto_up_row_var_unchanged.yu`.
As in `erase`, the lambda annotation supplies the shape. The latent row
is quantified in the instance, independently of any finite list. -/
def runAbstract (annotation : CTy n Key (.arrow .atom .atom)) (unit : Atom) :
    Expr n Key Atom [] (.arrow (.arrow .atom .atom) .atom) :=
  .lam annotation (.app (.var .here) (.lit unit))

open RecursiveRows (SetRow)
open InfiniteRowHygiene (Included emptyRow)

/-- The principal result row is precisely the callback row. In particular
neither a different key nor the same key at a different signed weight can
replace a required occurrence. This concerns the resolved application,
not the elaboration of declarations or the insertion of an error cast. -/
theorem runAbstract_exact (annotation : CTy n Key (.arrow .atom .atom)) (unit : Atom)
    (e r : SetRow n Key) :
    Instance (infer (α := Empty) [] (.last (runAbstract annotation unit))) Empty.elim
      (.arrow (.arrow (.base .unit) emptyRow (.base .unit) e) emptyRow (.base .unit) r,
        emptyRow) ↔ Included e r := by
  constructor
  · intro ok mark member
    have valid := sound (α := Empty) [] (.last (runAbstract annotation unit)) Empty.elim
      _ Env.nil 1 ok ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩
    simp only [runAbstract, code, eval, SafePrefix, Env.cons_here] at valid
    let callback : Value n Key Atom (.arrow .atom .atom) :=
      fun _ => .request mark unit (fun response => .pure response)
    have allowed : TypeHolds (.arrow (.base .unit) emptyRow (.base .unit) e)
        (.arrow .atom .atom) callback :=
      fun _ _ _ => ⟨⟨member, fun _ => trivial⟩, fun _ => rfl⟩
    exact (valid (.pure callback) trivial allowed).1.1
  · intro le
    let arg := Comp.pure (Model n Key) (.base .unit)
    let out : CoreComp n Key := (.base .unit, e)
    let cb := Comp.pure (Model n Key) (Comp.arrow (Model n Key) arg out)
    refine (closed_exact (runAbstract annotation unit) _).mpr ?_
    simp only [runAbstract, erase, OperationalCorrespondence.varIndex]
    apply RecursiveEffects.Typing.lam (a := cb) (b := (.base .unit, r))
    · apply RecursiveEffects.Typing.app (a := arg) (b := out) (ef := emptyRow)
      · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
      · exact .lit ⟨.refl _, fun _ h => h⟩
      · exact ⟨.refl _, fun mark h => h.elim False.elim (le mark)⟩
    · exact ⟨.refl _, fun _ h => h⟩

private theorem closedLambda_instances {a b : Shape} (annotation : CTy n Key a)
    (body : Expr n Key Atom [a] b) :
    ∃ scheme : Scheme Key (Fin n) Empty,
      generalize [] (.head [true]) (.lam annotation body) = some scheme ∧
      ∀ ty : CoreType n Key, Instance scheme Empty.elim (ty, emptyRow) ↔
        Instance (infer (α := Empty) [] (.last (.lam annotation body))) Empty.elim
          (ty, emptyRow) := by
  have eligible : nonexpansive (.head [true]) (erase (.lam annotation body)) := rfl
  obtain ⟨scheme, exported⟩ : ∃ scheme : Scheme Key (Fin n) Empty,
      generalize [] (.head [true]) (.lam annotation body) = some scheme := by
    unfold generalize
    rw [ite_eq_left eligible]
    exact ⟨_, rfl⟩
  refine ⟨scheme, exported, fun ty => ?_⟩
  have related : Related (n := n) (Key := Key) (α := Empty) Empty.elim [] [] :=
    RecursiveEffects.EnvRel.nil _ _ _ _
  rw [(generalized_binding exported related).2, CoreBindingTyping, BindingTyping.poly_iff]
  refine Iff.trans ?_ (closed_exact (.lam annotation body) (ty, emptyRow)).symm
  exact ⟨And.left, fun h => ⟨h, fun _ m => m⟩⟩

/-- A single exported scheme works at every row, with both directions
of the row condition preserved after generalization. -/
theorem runAbstract_generalized (annotation : CTy n Key (.arrow .atom .atom)) (unit : Atom) :
    ∃ scheme : Scheme Key (Fin n) Empty,
      generalize [] (.head [true]) (runAbstract annotation unit) = some scheme ∧
      ∀ e r : SetRow n Key, Instance scheme Empty.elim
        (.arrow (.arrow (.base .unit) emptyRow (.base .unit) e) emptyRow (.base .unit) r,
          emptyRow) ↔ Included e r := by
  obtain ⟨scheme, exported, same⟩ := closedLambda_instances annotation
    (.app (.var .here) (.lit unit))
  exact ⟨scheme, exported, fun e r => (same _).trans (runAbstract_exact annotation unit e r)⟩

/-- The pure client in the same fixture, for every literal (including 7).
The inferred scheme is used at a value binding. Unit and the literal are
both represented in the single existing atom carrier. -/
theorem runAbstract_pure (annotation : CTy n Key (.arrow .atom .atom)) (unit value : Atom) :
    let program : Block n Key Atom [] .atom :=
      .bind (.head [true]) (runAbstract annotation unit)
        (.last (.app (.var .here) (.lam (.pure .atom) (.lit value))))
    Instance (infer (α := Empty) [] program) Empty.elim (.base .unit, emptyRow) ∧
      eval Env.nil (code program) = .pure value := by
  let arg := Comp.pure (Model n Key) (.base .unit)
  let cb := Comp.pure (Model n Key) (Comp.arrow (Model n Key) arg arg)
  have action := (closed_exact (runAbstract annotation unit) _).mp
    ((runAbstract_exact annotation unit emptyRow emptyRow).mpr (fun _ h => h))
  refine ⟨?_, rfl⟩
  apply (infer_exact _ _ _ _ [] (RecursiveEffects.EnvRel.nil _ _ _ _)).mpr
  simp only [Block.Typing, runAbstract, erase, nonexpansive, remaining,
    Option.isSome, ↓reduceIte, OperationalCorrespondence.varIndex]
  refine ⟨⟨_, action⟩, ?_⟩
  apply RecursiveEffects.Typing.app (a := cb) (b := arg) (ef := emptyRow)
  · exact .var rfl (.poly action (fun _ h => h))
  · apply RecursiveEffects.Typing.lam (a := arg) (b := arg)
    · exact .lit ⟨.refl _, fun _ h => h⟩
    · exact ⟨.refl _, fun _ h => h⟩
  · exact ⟨.refl _, fun _ h => h.elim id id⟩

/-- The resolved read of a file reference in the two Y2
`tests/yulang/regressions/runtime/file_text_unscoped_*` cases. The
`ambient_set` packet retains its text component. The updater below is
the early return passed by `ref.get` in `lib/std/prelude.yu`. -/
def ambientRead (get set ret : Key) (path : Atom)
    (fallback : Expr n Key Atom [.atom] .atom) : Expr n Key Atom [] .atom :=
  .handler ret .atom
    (.letE (.request get (.lit path))
      (.request set (.app (.lam (.pure .atom) (.request ret (.var .here))) (.var .here))))
    fallback (.var .here)

/-- Every possible reply to the read returns immediately. Neither
the waiting write nor the ordinary return arm can run. -/
theorem ambientRead_tree (get set ret : Key) (path : Atom)
    (fallback : Expr n Key Atom [.atom] .atom) (distinct : get ≠ ret) :
    eval Env.nil (ambientRead get set ret path fallback) =
      .request (raw get) path (fun value => .pure value) := by
  have pass : ¬ Capturable [ret] (raw (n := n) get) := by
    simp [Capturable, raw, distinct]
  have stop : Capturable [ret] (raw (n := n) ret) := by
    simp [Capturable, raw]
  simp only [ambientRead, eval, Computation.bind, Env.cons_here,
    Computation.shallowHandle, ite_eq_right pass, ite_eq_left stop]

/-- The shallow handler in the caller can supply any backing text.
This is one resumption, without assuming recursive handler installation. -/
theorem ambientRead_resume (get set ret : Key) (path backing : Atom)
    (fallback : Expr n Key Atom [.atom] .atom) (distinct : get ≠ ret) :
    eval Env.nil (.handler get .atom (ambientRead get set ret path fallback)
      (.var .here) (.app (.var (.there .here)) (.lit backing))) = .pure backing := by
  have capture : Capturable [get] (raw (n := n) get) := by
    simp [Capturable, raw]
  simp only [eval, ambientRead_tree get set ret path fallback distinct,
    Computation.shallowHandle, ite_eq_left capture, Env.cons_there, Env.cons_here,
    Computation.bind]

/-- Static and operational bounds differ here. All operations have an
atomic response in this model. Thus the set following return is statically
charged even though its continuation is discarded in `ambientRead_tree`. -/
theorem ambientRead_exact (get set ret : Key) (path : Atom) (r : SetRow n Key)
    (readKey : get ≠ ret) (writeKey : set ≠ ret) :
    Instance (infer (α := Empty) [] (.last (ambientRead get set ret path (.var .here))))
      Empty.elim (.base .unit, r) ↔ r (raw get) ∧ r (raw set) := by
  constructor
  · intro ok
    have valid := sound (α := Empty) [] (.last (ambientRead get set ret path (.var .here)))
      Empty.elim (.base .unit, r) Env.nil 1 ok
      ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩
    simp only [code, ambientRead_tree get set ret path _ readKey, SafePrefix] at valid
    refine ⟨valid.1, ?_⟩
    have typed := (closed_exact _ _).mp ok
    simp only [ambientRead, erase] at typed
    cases typed with
    | handler action _ _ _ charge =>
      cases action with
      | letValue impossible _ _ => contradiction
      | letComputed _ write bound =>
        cases write with
        | request _ _ sent =>
          have notCaught : ¬ Capturable [ret] (raw (n := n) set) := by
            simp [Capturable, raw, writeKey]
          exact charge _ (.inl ⟨bound.2 _ (.inr (sent _ (.inr (.inl rfl)))), notCaught⟩)
  · rintro ⟨read, write⟩
    let unit := Comp.pure (Model n Key) (.base .unit)
    let one := fun k : Key => ((.base .unit, fun mark => mark = raw k) : CoreComp n Key)
    let after : CoreComp n Key := (.base .unit, fun mark => mark = raw ret ∨ mark = raw set)
    let action : CoreComp n Key :=
      (.base .unit, fun mark => mark = raw get ∨ mark = raw ret ∨ mark = raw set)
    refine (closed_exact _ _).mpr ?_
    simp only [ambientRead, erase, OperationalCorrespondence.varIndex]
    apply RecursiveEffects.Typing.handler (input := action) (returned := unit) (operated := unit)
    · apply RecursiveEffects.Typing.letComputed (a := one get) (b := after)
      · apply RecursiveEffects.Typing.request (er := emptyRow)
        · exact .lit ⟨.refl _, fun _ h => h⟩
        · exact .refl _
        · exact fun _ h => h.elim False.elim (fun e => e.elim id False.elim)
      · apply RecursiveEffects.Typing.request (er := (one ret).2)
        · apply RecursiveEffects.Typing.app (a := unit) (b := one ret) (ef := emptyRow)
          · apply RecursiveEffects.Typing.lam (a := unit) (b := one ret)
            · apply RecursiveEffects.Typing.request (er := emptyRow)
              · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
              · exact .refl _
              · exact fun _ h => h.elim False.elim (fun e => e.elim id False.elim)
            · exact ⟨.refl _, fun _ h => h⟩
          · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
          · exact ⟨.refl _, fun _ h => h.elim False.elim id⟩
        · exact .refl _
        · exact fun _ h => h.elim Or.inl (fun e => e.elim Or.inr False.elim)
      · exact ⟨.refl _, fun _ h => h⟩
    · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
    · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
    · exact .unionElim (.refl _) (.refl _)
    · rintro mark (⟨h, outside⟩ | bad | bad) <;> try exact False.elim bad
      change mark = raw get ∨ mark = raw ret ∨ mark = raw set at h
      rcases h with rfl | rfl | rfl
      · exact read
      · exact False.elim (outside ⟨by simp [signatures, raw], fun _ => rfl⟩)
      · exact write

/-- Body of the closure in `lib/std/io/file.yu`'s `text`, after acquiring
the reference. The environment slot is the updater. As in `ambientRead`,
the write packet retains the new contents only. -/
def ambientTransform (get set : Key) (path : Atom) :
    Expr n Key Atom [.arrow .atom .atom] .atom :=
  .letE (.request get (.lit path))
    (.letE (.app (.var (.there .here)) (.var .here))
      (.request set (.var .here)))

/-- The updater receives the answer from this call. Each branch that
returns new contents requests a write. Intervening requests retain their
marks and payloads, with the pending write in their resumptions. -/
theorem ambientTransform_tree (get set : Key) (path : Atom)
    (update : Value n Key Atom (.arrow .atom .atom)) :
    eval (Env.cons (.pure update) Env.nil) (ambientTransform get set path) =
      .request (raw get) path (fun current =>
        (update (.pure current)).bind (fun next =>
          .request (raw set) next (fun answer => .pure answer))) := by
  simp only [ambientTransform, eval, Env.cons_here, Env.cons_there, Computation.bind]

/-- When the interrupt arm discards its resumption, the enclosing write
occurs only on a normal return of the updater. The equation covers every
depth of the callback tree, including protected operations of the same key. -/
theorem ambientTransform_interrupt (get set stop : Key) (path : Atom)
    (update : Value n Key Atom (.arrow .atom .atom))
    (readKey : get ≠ stop) (writeKey : set ≠ stop) :
    eval (Env.cons (.pure update) Env.nil)
      (.handler stop .atom (ambientTransform get set path) (.var .here) (.var .here)) =
      .request (raw get) path (fun current =>
        Computation.shallowHandle [stop]
          (fun next => .request (raw set) next (fun answer => .pure answer))
          (fun _ payload _ => .pure payload) (update (.pure current))) := by
  have read : ¬ Capturable [stop] (raw (n := n) get) := by
    simp [Capturable, raw, readKey]
  have write : ¬ Capturable [stop] (raw (n := n) set) := by
    simp [Capturable, raw, writeKey]
  simp only [eval, ambientTransform_tree, Env.cons_here, Computation.shallowHandle,
    ite_eq_right read]
  refine congrArg (Computation.request (raw get) path) (funext fun current => ?_)
  induction update (.pure current) with
  | pure next =>
    simp only [Computation.bind, Computation.shallowHandle, ite_eq_right write]
  | request mark payload resume ih =>
    by_cases caught : Capturable [stop] mark
    · simp only [Computation.bind, Computation.shallowHandle, ite_eq_left caught]
    · simp only [Computation.bind, Computation.shallowHandle, ite_eq_right caught]
      exact congrArg (Computation.request mark payload) (funext ih)

private theorem callback_bound {body : Expr n Key Atom [.arrow .atom .atom] .atom}
    {annotation : CTy n Key (.arrow .atom .atom)} {e r : SetRow n Key}
    (ok : Instance (infer (α := Empty) [] (.last (.lam annotation body))) Empty.elim
      (.arrow (.arrow (.base .unit) emptyRow (.base .unit) e) emptyRow (.base .unit) r,
        emptyRow))
    (update : Value n Key Atom (.arrow .atom .atom))
    (allowed : TypeHolds (.arrow (.base .unit) emptyRow (.base .unit) e)
      (.arrow .atom .atom) update) :
    InfiniteRowHygiene.BoundedBy r (eval (Env.cons (.pure update) Env.nil) body) := by
  have valid := sound (α := Empty) [] (.last (.lam annotation body)) Empty.elim _ Env.nil 1 ok
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩
  simp only [code, eval, SafePrefix] at valid
  exact (valid (.pure update) trivial allowed).1

omit [DecidableEq Key] in
private theorem ambientTransform_body (get set : Key) (path : Atom) (e r : SetRow n Key)
    (read : r (raw get)) (write : r (raw set)) (le : Included e r) :
    CoreTyping [.mono (.arrow (.base .unit) emptyRow (.base .unit) e, emptyRow)]
      (erase (ambientTransform get set path)) (.base .unit, r) := by
  let unit := Comp.pure (Model n Key) (.base .unit)
  let out : CoreComp n Key := (.base .unit, e)
  let one := fun k : Key => ((.base .unit, fun mark => mark = raw k) : CoreComp n Key)
  let after : CoreComp n Key := (.base .unit, fun mark => e mark ∨ mark = raw set)
  simp only [ambientTransform, erase, OperationalCorrespondence.varIndex]
  apply RecursiveEffects.Typing.letComputed (a := one get) (b := after)
  · apply RecursiveEffects.Typing.request (er := emptyRow)
    · exact .lit ⟨.refl _, fun _ h => h⟩
    · exact .refl _
    · exact fun _ h => h.elim False.elim (fun v => v.elim id False.elim)
  · apply RecursiveEffects.Typing.letComputed (a := out) (b := one set)
    · apply RecursiveEffects.Typing.app (a := unit) (b := out) (ef := emptyRow)
      · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
      · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
      · exact ⟨.refl _, fun _ h => h.elim False.elim id⟩
    · apply RecursiveEffects.Typing.request (er := emptyRow)
      · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
      · exact .refl _
      · exact fun _ h => h.elim False.elim (fun v => v.elim id False.elim)
    · exact ⟨.refl _, fun _ h => h⟩
  · refine ⟨.refl _, ?_⟩
    rintro mark (rfl | h | rfl)
    · exact read
    · exact le _ h
    · exact write

/-- Without any purity restriction on the latent row of the updater, the
two raw requests and every signed occurrence of that row are necessary
and sufficient. The empty rows are for passing values and forming the closure. -/
theorem ambientTransform_exact (get set : Key) (path : Atom)
    (annotation : CTy n Key (.arrow .atom .atom)) (e r : SetRow n Key) :
    Instance (infer (α := Empty) [] (.last (.lam annotation (ambientTransform get set path))))
      Empty.elim
      (.arrow (.arrow (.base .unit) emptyRow (.base .unit) e) emptyRow (.base .unit) r,
        emptyRow) ↔ r (raw get) ∧ r (raw set) ∧ Included e r := by
  constructor
  · intro ok
    let constant : Value n Key Atom (.arrow .atom .atom) := fun _ => .pure path
    have both := callback_bound ok constant (fun _ _ _ => ⟨trivial, rfl⟩)
    simp only [ambientTransform_tree] at both
    refine ⟨both.1, (both.2 path).1, fun mark member => ?_⟩
    let witness : Value n Key Atom (.arrow .atom .atom) :=
      fun _ => .request mark path (fun x => .pure x)
    have propagated := callback_bound ok witness
      (fun _ _ _ => ⟨⟨member, fun _ => trivial⟩, fun _ => rfl⟩)
    simp only [ambientTransform_tree] at propagated
    exact (propagated.2 path).1
  · rintro ⟨read, write, le⟩
    exact (closed_exact _ _).mpr (.lam (ambientTransform_body get set path e r read write le)
      ⟨.refl _, fun _ h => h⟩)

/-- Only the occurrences actually available to the interrupting arm can
be removed. Signed occurrences of the very same operation may remain. -/
theorem ambientTransform_interrupt_exact (get set stop : Key) (path : Atom)
    (annotation : CTy n Key (.arrow .atom .atom)) (e r : SetRow n Key)
    (readKey : get ≠ stop) (writeKey : set ≠ stop) :
    Instance (infer (α := Empty) [] (.last (.lam annotation
      (.handler stop .atom (ambientTransform get set path) (.var .here) (.var .here)))))
      Empty.elim
      (.arrow (.arrow (.base .unit) emptyRow (.base .unit) e) emptyRow (.base .unit) r,
        emptyRow) ↔ r (raw get) ∧ r (raw set) ∧
          Included (InfiniteRowHygiene.residualRow [stop] e) r := by
  constructor
  · intro ok
    let constant : Value n Key Atom (.arrow .atom .atom) := fun _ => .pure path
    have both := callback_bound ok constant (fun _ _ _ => ⟨trivial, rfl⟩)
    simp only [ambientTransform_interrupt get set stop path _ readKey writeKey] at both
    refine ⟨both.1, (both.2 path).1, ?_⟩
    rintro mark ⟨member, outside⟩
    let witness : Value n Key Atom (.arrow .atom .atom) :=
      fun _ => .request mark path (fun x => .pure x)
    have propagated := callback_bound ok witness
      (fun _ _ _ => ⟨⟨member, fun _ => trivial⟩, fun _ => rfl⟩)
    simp only [ambientTransform_interrupt get set stop path _ readKey writeKey] at propagated
    have after := propagated.2 path
    simp only [witness, Computation.shallowHandle, ite_eq_right outside] at after
    exact after.1
  · rintro ⟨read, write, le⟩
    let input : SetRow n Key := fun mark => mark = raw get ∨ mark = raw set ∨ e mark
    have action := ambientTransform_body get set path e input (.inl rfl)
      (.inr (.inl rfl)) (fun _ h => .inr (.inr h))
    refine (closed_exact _ _).mpr ?_
    apply RecursiveEffects.Typing.lam
      (a := ((.arrow (.base .unit) emptyRow (.base .unit) e, emptyRow) : CoreComp n Key))
      (b := ((.base .unit, r) : CoreComp n Key))
    · let unit := Comp.pure (Model n Key) (.base .unit)
      apply RecursiveEffects.Typing.handler (input := ((.base .unit, input) : CoreComp n Key))
        (returned := unit) (operated := unit)
      · exact action
      · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
      · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
      · exact .unionElim (.refl _) (.refl _)
      · rintro mark (⟨h, outside⟩ | bad | bad) <;> try exact False.elim bad
        rcases h with rfl | rfl | h
        · exact read
        · exact write
        · exact le _ ⟨h, outside⟩
    · exact ⟨.refl _, fun _ h => h⟩

/-- A single generalized value accepts different callback rows. -/
theorem ambientTransform_generalized (get set : Key) (path : Atom)
    (annotation : CTy n Key (.arrow .atom .atom)) :
    ∃ scheme : Scheme Key (Fin n) Empty,
      generalize [] (.head [true]) (.lam annotation (ambientTransform get set path)) =
        some scheme ∧
      ∀ e r : SetRow n Key, Instance scheme Empty.elim
        (.arrow (.arrow (.base .unit) emptyRow (.base .unit) e) emptyRow (.base .unit) r,
          emptyRow) ↔ r (raw get) ∧ r (raw set) ∧ Included e r := by
  obtain ⟨scheme, exported, same⟩ := closedLambda_instances annotation
    (ambientTransform get set path)
  exact ⟨scheme, exported, fun e r =>
    (same _).trans (ambientTransform_exact get set path annotation e r)⟩

/-- The resolved context in Y2's `std::text::config::load`. Its free
function handles the answer, including the parse on success. The core
has no eliminator for tags of an opaque atom. -/
def configLoad (load : Key) (path : Atom) : Expr n Key Atom [.arrow .atom .atom] .atom :=
  .letE (.request load (.lit path)) (.app (.var (.there .here)) (.var .here))

theorem configLoad_tree (load : Key) (path : Atom)
    (decode : Value n Key Atom (.arrow .atom .atom)) :
    eval (Env.cons (.pure decode) Env.nil) (configLoad load path) =
      .request (raw load) path (fun reply => decode (.pure reply)) := by
  simp only [configLoad, eval, Env.cons_here, Env.cons_there, Computation.bind]

/-- The decoder's latent row flows into the result without changing any
signed occurrence. It is independent of the raw load request. -/
theorem configLoad_exact (load : Key) (path : Atom)
    (annotation : CTy n Key (.arrow .atom .atom)) (e r : SetRow n Key) :
    Instance (infer (α := Empty) [] (.last (.lam annotation (configLoad load path))))
      Empty.elim
      (.arrow (.arrow (.base .unit) emptyRow (.base .unit) e) emptyRow (.base .unit) r,
        emptyRow) ↔ r (raw load) ∧ Included e r := by
  constructor
  · intro ok
    let constant : Value n Key Atom (.arrow .atom .atom) := fun _ => .pure path
    have read := callback_bound ok constant (fun _ _ _ => ⟨trivial, rfl⟩)
    simp only [configLoad_tree] at read
    refine ⟨read.1, fun mark member => ?_⟩
    let witness : Value n Key Atom (.arrow .atom .atom) :=
      fun _ => .request mark path (fun x => .pure x)
    have propagated := callback_bound ok witness
      (fun _ _ _ => ⟨⟨member, fun _ => trivial⟩, fun _ => rfl⟩)
    simp only [configLoad_tree] at propagated
    exact (propagated.2 path).1
  · rintro ⟨read, le⟩
    let unit := Comp.pure (Model n Key) (.base .unit)
    let out : CoreComp n Key := (.base .unit, e)
    let cb := Comp.pure (Model n Key) (Comp.arrow (Model n Key) unit out)
    let get : CoreComp n Key := (.base .unit, fun mark => mark = raw load)
    refine (closed_exact _ _).mpr ?_
    simp only [configLoad, erase, OperationalCorrespondence.varIndex]
    apply RecursiveEffects.Typing.lam (a := cb) (b := (.base .unit, r))
    · apply RecursiveEffects.Typing.letComputed (a := get) (b := out)
      · apply RecursiveEffects.Typing.request (er := emptyRow)
        · exact .lit ⟨.refl _, fun _ h => h⟩
        · exact .refl _
        · exact fun _ h => h.elim False.elim (fun v => v.elim id False.elim)
      · apply RecursiveEffects.Typing.app (a := unit) (b := out) (ef := emptyRow)
        · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
        · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
        · exact ⟨.refl _, fun _ h => h.elim False.elim id⟩
      · refine ⟨.refl _, ?_⟩
        rintro mark (rfl | h)
        · exact read
        · exact le _ h
    · exact ⟨.refl _, fun _ h => h⟩

/-- The two raw requests of the Y2 signature, conditional on the decoder
being assigned exactly the error row. -/
theorem configLoad_signature (load ioErr : Key) (path : Atom)
    (annotation : CTy n Key (.arrow .atom .atom)) (r : SetRow n Key) :
    Instance (infer (α := Empty) [] (.last (.lam annotation (configLoad load path))))
      Empty.elim
      (.arrow (.arrow (.base .unit) emptyRow (.base .unit) (fun mark => mark = raw ioErr))
        emptyRow (.base .unit) r, emptyRow) ↔ r (raw load) ∧ r (raw ioErr) := by
  refine (configLoad_exact load path annotation (fun mark => mark = raw ioErr) r).trans ?_
  refine and_congr_right fun _ => ⟨fun le => le _ rfl, ?_⟩
  rintro member _ rfl
  exact member

/-- Conditional on the decoded observations of two responses, the same
continuation handles both. A real error response forces the raw error
occurrence in addition to load, even when a successful answer is possible.
The continuation of the error request remains abstract. -/
theorem configLoad_responses (load ioErr : Key) (path good bad parsed failure : Atom)
    (annotation : CTy n Key (.arrow .atom .atom)) (e r : SetRow n Key)
    (decode : Value n Key Atom (.arrow .atom .atom)) (tail : Atom → Tree n Key Atom .atom)
    (returns : decode (.pure good) = .pure parsed)
    (raises : decode (.pure bad) = .request (raw ioErr) failure tail)
    (allowed : TypeHolds (.arrow (.base .unit) emptyRow (.base .unit) e)
      (.arrow .atom .atom) decode)
    (ok : Instance (infer (α := Empty) [] (.last (.lam annotation (configLoad load path))))
      Empty.elim
      (.arrow (.arrow (.base .unit) emptyRow (.base .unit) e) emptyRow (.base .unit) r,
        emptyRow)) :
    r (raw load) ∧ r (raw ioErr) ∧
    ∃ k : Atom → Tree n Key Atom .atom,
      eval (Env.cons (.pure decode) Env.nil) (configLoad load path) =
        .request (raw load) path k ∧
      k good = .pure parsed ∧ k bad = .request (raw ioErr) failure tail ∧
      ∀ reply, eval (Env.cons (.pure decode) Env.nil)
        (.handler load .atom (configLoad load path) (.var .here)
          (.app (.var (.there .here)) (.lit reply))) = k reply := by
  have bound := callback_bound ok decode allowed
  simp only [configLoad_tree] at bound
  have failed : Computation.AllRequests r (decode (.pure bad)) := bound.2 bad
  rw [raises] at failed
  refine ⟨bound.1, failed.1, _, configLoad_tree load path decode, returns, raises, ?_⟩
  intro reply
  have capture : Capturable [load] (raw (n := n) load) := by
    simp [Capturable, raw]
  simp only [eval, configLoad_tree, Computation.shallowHandle, ite_eq_left capture,
    Env.cons_there, Env.cons_here, Computation.bind]

/-- The common suffix of the two Y2 server entry points after a
successful listen. Retain the received packet alongside the raw results. -/
def serverExchange (accept : Key) (listener : Atom) (replies : Expr n Key Atom [.atom] s) :
    Expr n Key Atom [] (.pair .atom s) :=
  .letE (.request accept (.lit listener)) (.pair (.var .here) replies)

/-- An echo uses exactly the slot and bytes of the request. -/
def serverReply (respond : Key) : Expr n Key Atom [.atom] .atom :=
  .request respond (.var .here)

theorem serverEcho_tree (accept respond : Key) (listener : Atom) :
    eval Env.nil (serverExchange (n := n) accept listener (serverReply respond)) =
      .request (raw accept) listener (fun req =>
        .request (raw respond) req (fun answer => .pure (req, answer))) := by
  simp only [serverExchange, serverReply, eval, Env.cons_here, Computation.bind]

theorem serverDouble_tree (accept respond : Key) (listener : Atom) :
    eval Env.nil (serverExchange (n := n) accept listener
      (.pair (serverReply respond) (serverReply respond))) =
      .request (raw accept) listener (fun req =>
        .request (raw respond) req (fun first =>
          .request (raw respond) req (fun second => .pure (req, first, second)))) := by
  simp only [serverExchange, serverReply, eval, Env.cons_here, Computation.bind]

omit [DecidableEq Key] in
private theorem serverReply_typed (respond : Key) (r : SetRow n Key) (sent : r (raw respond)) :
    CoreTyping [.mono (.base .unit, emptyRow)]
      (erase (serverReply (Atom := Atom) respond)) (.base .unit, r) := by
  simp only [serverReply, erase, OperationalCorrespondence.varIndex]
  apply RecursiveEffects.Typing.request (er := emptyRow)
  · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
  · exact .refl _
  · rintro _ (bad | rfl | bad)
    · exact False.elim bad
    · exact sent
    · exact False.elim bad

private theorem serverExchange_typed (accept : Key) (listener : Atom)
    (replies : Expr n Key Atom [.atom] s) (ty : CoreType n Key) (r : SetRow n Key)
    (received : r (raw accept))
    (typed : CoreTyping [.mono (.base .unit, emptyRow)] (erase replies) (ty, r)) :
    Instance (infer (α := Empty) [] (.last (serverExchange accept listener replies)))
      Empty.elim (.pair (.base .unit) ty, r) := by
  let unit := Comp.pure (Model n Key) (.base .unit)
  let input : CoreComp n Key := (.base .unit, r)
  let answer : CoreComp n Key := (ty, r)
  let result : CoreComp n Key := (.pair (.base .unit) ty, r)
  refine (closed_exact _ _).mpr ?_
  simp only [serverExchange, erase, OperationalCorrespondence.varIndex]
  apply RecursiveEffects.Typing.letComputed (a := input) (b := result)
  · apply RecursiveEffects.Typing.request (er := emptyRow)
    · exact .lit ⟨.refl _, fun _ h => h⟩
    · exact .refl _
    · rintro _ (bad | rfl | bad)
      · exact False.elim bad
      · exact received
      · exact False.elim bad
  · apply RecursiveEffects.Typing.pair (a := unit) (b := answer)
    · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
    · exact typed
    · exact ⟨.refl _, fun _ h => h.elim False.elim id⟩
  · exact ⟨.refl _, fun _ h => h.elim id id⟩

theorem serverEcho_exact (accept respond : Key) (listener : Atom) (r : SetRow n Key) :
    Instance (infer (α := Empty) []
      (.last (serverExchange accept listener (serverReply respond))))
      Empty.elim (.pair (.base .unit) (.base .unit), r) ↔ r (raw accept) ∧ r (raw respond) := by
  constructor
  · intro ok
    have valid := sound (α := Empty) [] _ Empty.elim _ Env.nil 2 ok
      ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩
    simp only [code, serverEcho_tree, SafePrefix] at valid
    exact ⟨valid.1, (valid.2 listener).1⟩
  · rintro ⟨received, sent⟩
    exact serverExchange_typed accept listener _ _ r received (serverReply_typed respond r sent)

theorem serverDouble_exact (accept respond : Key) (listener : Atom) (r : SetRow n Key) :
    Instance (infer (α := Empty) [] (.last (serverExchange accept listener
      (.pair (serverReply respond) (serverReply respond)))))
      Empty.elim (.pair (.base .unit) (.pair (.base .unit) (.base .unit)), r) ↔
        r (raw accept) ∧ r (raw respond) := by
  constructor
  · intro ok
    have valid := sound (α := Empty) [] _ Empty.elim _ Env.nil 3 ok
      ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩
    simp only [code, serverDouble_tree, SafePrefix] at valid
    exact ⟨valid.1, ((valid.2 listener).2 listener).1⟩
  · rintro ⟨received, sent⟩
    refine serverExchange_typed accept listener _ _ r received ?_
    have reply := serverReply_typed (Atom := Atom) respond r sent
    exact .pair reply reply ⟨.refl _, fun _ h => h.elim id id⟩

/-- Source order in the wrappers using `req.respond`. The binding
after the raw response forces unwrap before returning the packet. -/
def serverUnwrap (accept respond : Key) (listener : Atom) :
    Expr n Key Atom [.arrow .atom .atom] .atom :=
  .letE (.request accept (.lit listener))
    (.letE (.request respond (.var .here))
      (.letE (.app (.var (.there (.there .here))) (.var .here))
        (.var (.there (.there .here)))))

theorem serverUnwrap_tree (accept respond : Key) (listener : Atom)
    (unwrap : Value n Key Atom (.arrow .atom .atom)) :
    eval (Env.cons (.pure unwrap) Env.nil) (serverUnwrap accept respond listener) =
      .request (raw accept) listener (fun req => .request (raw respond) req (fun answer =>
        (unwrap (.pure answer)).bind (fun _ => .pure req))) := by
  simp only [serverUnwrap, eval, Computation.bind, Env.cons_here, Env.cons_there]

/-- A throwing unwrap contributes its latent row separately from the two
raw server operations. The unwrapped response is not returned by the echo. -/
theorem serverUnwrap_exact (accept respond : Key) (listener : Atom)
    (annotation : CTy n Key (.arrow .atom .atom)) (e r : SetRow n Key) :
    Instance (infer (α := Empty) [] (.last (.lam annotation (serverUnwrap accept respond listener))))
      Empty.elim
      (.arrow (.arrow (.base .unit) emptyRow (.base .unit) e) emptyRow (.base .unit) r,
        emptyRow) ↔ r (raw accept) ∧ r (raw respond) ∧ Included e r := by
  constructor
  · intro ok
    let constant : Value n Key Atom (.arrow .atom .atom) := fun _ => .pure listener
    have both := callback_bound ok constant (fun _ _ _ => ⟨trivial, rfl⟩)
    simp only [serverUnwrap_tree] at both
    refine ⟨both.1, (both.2 listener).1, fun mark member => ?_⟩
    let witness : Value n Key Atom (.arrow .atom .atom) :=
      fun _ => .request mark listener (fun x => .pure x)
    have propagated := callback_bound ok witness
      (fun _ _ _ => ⟨⟨member, fun _ => trivial⟩, fun _ => rfl⟩)
    simp only [serverUnwrap_tree] at propagated
    exact ((propagated.2 listener).2 listener).1
  · rintro ⟨received, sent, latent⟩
    let unit := Comp.pure (Model n Key) (.base .unit)
    let result : CoreComp n Key := (.base .unit, r)
    let out : CoreComp n Key := (.base .unit, e)
    let cb := Comp.pure (Model n Key) (Comp.arrow (Model n Key) unit out)
    refine (closed_exact _ _).mpr ?_
    simp only [serverUnwrap, erase, OperationalCorrespondence.varIndex]
    apply RecursiveEffects.Typing.lam (a := cb) (b := result)
    · apply RecursiveEffects.Typing.letComputed (a := result) (b := result)
      · apply RecursiveEffects.Typing.request (er := emptyRow)
        · exact .lit ⟨.refl _, fun _ h => h⟩
        · exact .refl _
        · rintro _ (bad | rfl | bad)
          · exact False.elim bad
          · exact received
          · exact False.elim bad
      · apply RecursiveEffects.Typing.letComputed (a := result) (b := result)
        · apply RecursiveEffects.Typing.request (er := emptyRow)
          · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
          · exact .refl _
          · rintro _ (bad | rfl | bad)
            · exact False.elim bad
            · exact sent
            · exact False.elim bad
        · apply RecursiveEffects.Typing.letComputed (a := out) (b := unit)
          · apply RecursiveEffects.Typing.app (a := unit) (b := out) (ef := emptyRow)
            · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
            · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
            · exact ⟨.refl _, fun _ h => h.elim False.elim id⟩
          · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
          · exact ⟨.refl _, fun mark h => h.elim (latent mark) False.elim⟩
        · exact ⟨.refl _, fun _ h => h.elim id id⟩
      · exact ⟨.refl _, fun _ h => h.elim id id⟩
    · exact ⟨.refl _, fun _ h => h⟩

/-- One shallow response step of Y2's in-process mock server. The slots
of the logged packets represent `responded_slots`. The residual tree is
returned explicitly so a later response can use the updated log. -/
def serverRespond (respond : Key) (slot : Atom → Nat) (ok closed : Atom) (sent : List Atom)
    (tree : Tree n Key Atom s) :
    Computation n Key Atom Atom (List Atom × Tree n Key Atom s) :=
  Computation.shallowHandle [respond]
    (fun value => .pure (sent, .pure value))
    (fun _ packet k =>
      if slot packet ∈ sent.map slot then .pure (sent, k closed)
      else .pure (sent ++ [packet], k ok)) tree

theorem serverRespond_fresh (respond : Key) (slot : Atom → Nat) (ok closed : Atom)
    (sent : List Atom) (packet : Atom) (k : Atom → Tree n Key Atom s)
    (fresh : slot packet ∉ sent.map slot) :
    serverRespond respond slot ok closed sent (.request (raw respond) packet k) =
      .pure (sent ++ [packet], k ok) := by
  have capture : Capturable [respond] (raw (n := n) respond) := by
    simp [Capturable, raw]
  simp only [serverRespond, Computation.shallowHandle, ite_eq_left capture, ite_eq_right fresh]

/-- The slot alone is checked, even if the bytes of a retry differ.
A closed result is returned to the continuation without another output. -/
theorem serverRespond_closed (respond : Key) (slot : Atom → Nat) (ok closed : Atom)
    (sent : List Atom) (packet : Atom) (k : Atom → Tree n Key Atom s)
    (used : slot packet ∈ sent.map slot) :
    serverRespond respond slot ok closed sent (.request (raw respond) packet k) =
      .pure (sent, k closed) := by
  have capture : Capturable [respond] (raw (n := n) respond) := by
    simp [Capturable, raw]
  simp only [serverRespond, Computation.shallowHandle, ite_eq_left capture, ite_eq_left used]

/-- Both accept events resume the same continuation, sharing a log but
receiving distinct fresh slots. Each echo contributes one output and
one packet for the final text conversion after a successful unwrap. -/
theorem serverEcho_roots (accept respond : Key) (listener : Atom) (slot : Atom → Nat)
    (ok closed first second unit : Atom) (sent : List Atom)
    (unwrap : Value n Key Atom (.arrow .atom .atom)) (success : unwrap (.pure ok) = .pure unit)
    (fresh₁ : slot first ∉ sent.map slot) (fresh₂ : slot second ∉ sent.map slot)
    (different : slot second ≠ slot first) :
    ∃ k : Atom → Tree n Key Atom .atom,
      eval (Env.cons (.pure unwrap) Env.nil) (serverUnwrap accept respond listener) =
        .request (raw accept) listener k ∧
      ((serverRespond respond slot ok closed sent (k first)).bind fun left =>
        (serverRespond respond slot ok closed left.1 (k second)).bind fun right =>
          .pure (right.1, left.2, right.2)) =
        .pure (sent ++ [first, second], .pure first, .pure second) := by
  refine ⟨_, serverUnwrap_tree accept respond listener unwrap, ?_⟩
  have fresh : slot second ∉ (sent ++ [first]).map slot := by
    simp [fresh₂, different]
  simp only [serverRespond_fresh respond slot ok closed sent first _ fresh₁,
    serverRespond_fresh respond slot ok closed (sent ++ [first]) second _ fresh,
    success, Computation.bind, List.append_assoc, List.cons_append, List.nil_append]

/-- Reinstall the response handler for the second raw call in the double
response fixture. The updated log is already available to this call. -/
def serverRespondTwice (respond : Key) (slot : Atom → Nat) (ok closed : Atom)
    (sent : List Atom) (tree : Tree n Key Atom s) :=
  (serverRespond respond slot ok closed sent tree).bind fun step =>
    serverRespond respond slot ok closed step.1 step.2

private theorem serverDouble_branch (respond : Key) (slot : Atom → Nat) (ok closed : Atom)
    (sent : List Atom) (req : Atom) (fresh : slot req ∉ sent.map slot) :
    serverRespondTwice (n := n) (s := .pair .atom (.pair .atom .atom))
      respond slot ok closed sent (.request (raw respond) req (fun first =>
        .request (raw respond) req (fun second => .pure (req, first, second)))) =
      .pure (sent ++ [req], .pure (req, ok, closed)) := by
  have used : slot req ∈ (sent ++ [req]).map slot := by simp
  simp only [serverRespondTwice, serverRespond_fresh respond slot ok closed sent req _ fresh,
    Computation.bind, serverRespond_closed respond slot ok closed (sent ++ [req]) req _ used]

/-- Four response requests give only two outputs. Each branch obtains
both the successful and the typed closed result before its final case. -/
theorem serverDouble_roots (accept respond : Key) (listener : Atom) (slot : Atom → Nat)
    (ok closed first second : Atom) (sent : List Atom)
    (fresh₁ : slot first ∉ sent.map slot) (fresh₂ : slot second ∉ sent.map slot)
    (different : slot second ≠ slot first) :
    ∃ k : Atom → Tree n Key Atom (.pair .atom (.pair .atom .atom)),
      eval Env.nil (serverExchange accept listener
        (.pair (serverReply respond) (serverReply respond))) =
        .request (raw accept) listener k ∧
      ((serverRespondTwice respond slot ok closed sent (k first)).bind fun left =>
        (serverRespondTwice respond slot ok closed left.1 (k second)).bind fun right =>
          .pure (right.1, left.2, right.2)) =
        .pure (sent ++ [first, second], .pure (first, ok, closed), .pure (second, ok, closed)) := by
  refine ⟨_, serverDouble_tree accept respond listener, ?_⟩
  have fresh : slot second ∉ (sent ++ [first]).map slot := by
    simp [fresh₂, different]
  simp only [serverDouble_branch respond slot ok closed sent first fresh₁,
    serverDouble_branch respond slot ok closed (sent ++ [first]) second fresh,
    Computation.bind, List.append_assoc, List.cons_append, List.nil_append]

section OrderedProjection

variable {a b : Shape} {ι β : Type}

def projectedFields : Expr n Key Atom (.pair a b :: Γ) (.pair a b) :=
  .pair (.fst (.var .here)) (.snd (.var .here))

/-- Force the source once, then build the pair from the resolved fields. -/
def projectPair (source : Expr n Key Atom Γ (.pair a b)) : Expr n Key Atom Γ (.pair a b) :=
  .letE source projectedFields

/-- Equality of the entire evaluation trees, without assuming purity of
the computation that supplied the fields. -/
theorem projectPair_tree (source : Expr n Key Atom Γ (.pair a b))
    (env : Env (Tree n Key Atom) Γ) :
    eval env (projectPair source) = eval env source := by
  simp only [projectPair, projectedFields, eval, Env.cons_here, Computation.bind]
  induction eval env source with
  | pure value => rfl
  | request mark payload resume ih =>
    exact congrArg (Computation.request mark payload) (funext ih)

/-- Map applies the projection to an already obtained element. -/
theorem projectPair_call (source : Expr n Key Atom Γ (.pair a b))
    (annotation : CTy n Key (.pair a b)) (env : Env (Tree n Key Atom) Γ) :
    eval env (projectPair source) =
      (eval env source).bind (fun v =>
        (eval env (.lam annotation projectedFields)).bind (fun f => f (.pure v))) := rfl

omit [DecidableEq Key] in
private theorem projectedFields_typed (left right : CoreType n Key) :
    CoreTyping [.mono (.pair left right, emptyRow)]
      (erase (projectedFields (Atom := Atom) (Γ := []) (a := a) (b := b)))
      (.pair left right, emptyRow) := by
  let unit := Comp.pure (Model n Key)
  simp only [projectedFields, erase, OperationalCorrespondence.varIndex]
  apply RecursiveEffects.Typing.pair (a := unit left) (b := unit right)
  · apply RecursiveEffects.Typing.fst (a := left) (b := right) (er := emptyRow)
    · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
    · exact ⟨.refl _, fun _ h => h⟩
  · apply RecursiveEffects.Typing.snd (a := left) (b := right) (er := emptyRow)
    · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
    · exact ⟨.refl _, fun _ h => h⟩
  · exact ⟨.refl _, fun _ h => h.elim id id⟩

/-- For fixed runtime shapes, the same closed projection scheme can be
used at every pair of structural component types. -/
theorem projectPair_generalized (annotation : CTy n Key (.pair a b)) :
    ∃ scheme : Scheme Key (Fin n) Empty,
      generalize (Γ := []) [] (.head [true]) (.lam annotation (projectedFields (Atom := Atom))) =
        some scheme ∧
      ∀ left right : CoreType n Key, Instance scheme Empty.elim
        (.arrow (.pair left right) emptyRow (.pair left right) emptyRow, emptyRow) := by
  obtain ⟨scheme, exported, same⟩ := closedLambda_instances annotation
    (projectedFields (Atom := Atom))
  refine ⟨scheme, exported, fun left right => (same _).mpr ?_⟩
  exact (closed_exact _ _).mpr (.lam
    (projectedFields_typed (Atom := Atom) (a := a) (b := b) left right)
    ⟨.refl _, fun _ h => h⟩)

theorem projectPair_infer (source : Expr n Key Atom [] (.pair a b))
    (left right : CoreType n Key) (r : SetRow n Key)
    (typed : Instance (infer (α := Empty) [] (.last source)) Empty.elim (.pair left right, r)) :
    Instance (infer (α := Empty) [] (.last (projectPair source))) Empty.elim
      (.pair left right, r) := by
  let unit := Comp.pure (Model n Key)
  let product : CoreType n Key := .pair left right
  refine (closed_exact _ _).mpr ?_
  simp only [projectPair, erase]
  apply RecursiveEffects.Typing.letComputed
    (a := ((product, r) : CoreComp n Key)) (b := unit product)
  · exact (closed_exact _ _).mp typed
  · exact projectedFields_typed (Atom := Atom) (a := a) (b := b) left right
  · exact ⟨.refl _, fun _ h => h.elim id False.elim⟩

/-- Finite observations of an ordered traversal. The layout can vary
per element, e.g. when each contains a different number of entries.
The last atom occupies the empty tail and carries no element. -/
def orderedShape (layout : ι → Shape) : List ι → Shape
  | [] => .atom
  | x :: xs => .pair (layout x) (orderedShape layout xs)

def orderedType (ty : ι → CoreType n Key) : List ι → CoreType n Key
  | [] => .base .unit
  | x :: xs => .pair (ty x) (orderedType ty xs)

def orderedMap (layout : ι → Shape) (endValue : Atom)
    (f : ∀ x, Expr n Key Atom [] (layout x)) :
    (xs : List ι) → Expr n Key Atom [] (orderedShape layout xs)
  | [] => .lit endValue
  | x :: xs => .pair (f x) (orderedMap layout endValue f xs)

def readOrdered (layout : ι → Shape) (read : ∀ x, Value n Key Atom (layout x) → β) :
    (xs : List ι) → Value n Key Atom (orderedShape layout xs) → List β
  | [], _ => []
  | x :: xs, value => read x value.1 :: readOrdered layout read xs value.2

/-- The row bound is shared across the traversal; in particular, this
does not replace any input occurrence by another of a different weight. -/
theorem orderedMap_infer (layout : ι → Shape) (endValue : Atom)
    (f : ∀ x, Expr n Key Atom [] (layout x)) (ty : ι → CoreType n Key)
    (r : SetRow n Key) (xs : List ι)
    (typed : ∀ x ∈ xs, Instance (infer (α := Empty) [] (.last (f x))) Empty.elim (ty x, r)) :
    Instance (infer (α := Empty) [] (.last (orderedMap layout endValue f xs))) Empty.elim
      (orderedType ty xs, r) := by
  induction xs with
  | nil =>
    exact (closed_exact _ _).mpr (.lit ⟨.refl _, fun _ h => False.elim h⟩)
  | cons x xs ih =>
    have head := (closed_exact _ _).mp (typed x (by simp))
    have tail := (closed_exact _ _).mp (ih (fun y h => typed y (List.mem_cons_of_mem _ h)))
    exact (closed_exact _ _).mpr (.pair head tail ⟨.refl _, fun _ h => h.elim id id⟩)

/-- Mapping the projection across any ordered sequence of computations
preserves the full request tree. A common row and the original component
types still give an instance, including for unequal inner layouts. -/
theorem mapPairProjection (left right : ι → Shape) (endValue : Atom)
    (f : ∀ x, Expr n Key Atom [] (.pair (left x) (right x)))
    (aType bType : ι → CoreType n Key) (r : SetRow n Key) (xs : List ι)
    (typed : ∀ x ∈ xs, Instance (infer (α := Empty) [] (.last (f x))) Empty.elim
      (.pair (aType x) (bType x), r)) :
    let layout := fun x => Shape.pair (left x) (right x)
    let projected := orderedMap layout endValue (fun x => projectPair (f x)) xs
    Instance (infer (α := Empty) [] (.last projected)) Empty.elim
        (orderedType (fun x => .pair (aType x) (bType x)) xs, r) ∧
      eval Env.nil projected = eval Env.nil (orderedMap layout endValue f xs) := by
  refine ⟨orderedMap_infer _ _ _ _ _ _
    (fun x mem => projectPair_infer (f x) _ _ _ (typed x mem)), ?_⟩
  clear typed
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [orderedMap, eval, projectPair_tree, ih]
    rfl

/-- Reading the normal results in order agrees with ordinary list map. -/
theorem orderedMap_values (layout : ι → Shape) (endValue : Atom)
    (f : ∀ x, Expr n Key Atom [] (layout x))
    (read : ∀ x, Value n Key Atom (layout x) → β) (g : ι → β) (xs : List ι)
    (results : ∀ x ∈ xs, ∃ v, eval Env.nil (f x) = .pure v ∧ read x v = g x) :
    ∃ value, eval Env.nil (orderedMap layout endValue f xs) = .pure value ∧
      readOrdered layout read xs value = xs.map g := by
  induction xs with
  | nil => exact ⟨endValue, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨a, evalHead, observed⟩ := results x (by simp)
    obtain ⟨b, evalTail, rest⟩ := ih (fun y h => results y (List.mem_cons_of_mem _ h))
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [orderedMap, eval, evalHead, evalTail, Computation.bind]
      rfl
    · simp only [readOrdered, observed, rest, List.map_cons]

open InfiniteRowHygiene (BoundedBy)

omit [DecidableEq Key] in
private theorem bound_bind_constant {U V : Type} (answer : Atom) (r : SetRow n Key)
    (source : Computation n Key Atom Atom U) (next : U → Computation n Key Atom Atom V)
    (p : Prop) (same : ∀ v, BoundedBy r (next v) ↔ p) :
    BoundedBy r (source.bind next) ↔ BoundedBy r source ∧ p := by
  induction source with
  | pure v => exact (same v).trans ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | request mark payload resume ih =>
    constructor
    · intro h
      exact ⟨⟨h.1, fun v => ((ih v).mp (h.2 v)).1⟩, ((ih answer).mp (h.2 answer)).2⟩
    · rintro ⟨h, holds⟩
      exact ⟨h.1, fun v => (ih v).mpr ⟨h.2 v, holds⟩⟩

/-- An exact condition on request trees, including every possible
resumption. The terminating atom also witnesses a possible response. -/
theorem orderedMap_bound (layout : ι → Shape) (endValue : Atom)
    (f : ∀ x, Expr n Key Atom [] (layout x)) (r : SetRow n Key) (xs : List ι) :
    BoundedBy r (eval Env.nil (orderedMap layout endValue f xs)) ↔
      ∀ x ∈ xs, BoundedBy r (eval Env.nil (f x)) := by
  induction xs with
  | nil => exact ⟨(fun _ x h => nomatch h), fun _ => trivial⟩
  | cons x xs ih =>
    simp only [orderedMap, eval, List.forall_mem_cons]
    refine bound_bind_constant endValue r _ _ _ (fun _ => ?_)
    refine Iff.trans (bound_bind_constant endValue r _ _ True
      (fun _ => ⟨fun _ => trivial, fun _ => trivial⟩)) ?_
    exact (Iff.of_eq (and_true _)).trans ih

/-- An inferred instance bounds the requests of each individual
application, including those occurring after earlier requests resume. -/
theorem orderedMap_sound (layout : ι → Shape) (endValue : Atom)
    (f : ∀ x, Expr n Key Atom [] (layout x)) (ty : CoreType n Key) (r : SetRow n Key)
    (xs : List ι)
    (typed : Instance (infer (α := Empty) [] (.last (orderedMap layout endValue f xs)))
      Empty.elim (ty, r)) : ∀ x ∈ xs, BoundedBy r (eval Env.nil (f x)) := by
  have safe := fun d => sound (α := Empty) [] _ Empty.elim _ Env.nil d typed
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩
  apply (orderedMap_bound layout endValue f r xs).mp
  suffices observe : ∀ tree : Tree n Key Atom (orderedShape layout xs),
      (∀ d, SafePrefix (ty, r) d tree) → BoundedBy r tree from observe _ safe
  intro tree
  induction tree with
  | pure _ => exact fun _ => trivial
  | request mark payload resume ih =>
    exact fun h => ⟨(h 1).1, fun v => ih v (fun d => (h (d + 1)).2 v)⟩

/-- A finite observation of a named group with an ordered list of
two-field entries. There is a product for each entry, including repeats. -/
def groupLayout (group : Atom × List (Atom × Atom)) : Shape :=
  .pair .atom (orderedShape (fun _ => .pair .atom .atom) group.2)

def groupType (group : Atom × List (Atom × Atom)) : CoreType n Key :=
  .pair (.base .unit) (orderedType (fun _ => .pair (.base .unit) (.base .unit)) group.2)

def groupView (endValue : Atom) (group : Atom × List (Atom × Atom)) :
    Expr n Key Atom [] (groupLayout group) :=
  projectPair (.pair (.lit group.1)
    (orderedMap (fun _ => .pair .atom .atom) endValue
      (fun entry => .pair (.lit entry.1) (.lit entry.2)) group.2))

/-- Read both fields exclusively from the returned value. Only the
spine of the original list is consulted to locate its terminating atom. -/
def readGroup (group : Atom × List (Atom × Atom))
    (value : Value n Key Atom (groupLayout group)) : Atom × List (Atom × Atom) :=
  (value.1, readOrdered (fun _ => .pair .atom .atom)
    (fun _ pair => (pair.1, pair.2)) group.2 value.2)

private theorem groupView_typed (endValue : Atom) (group : Atom × List (Atom × Atom)) :
    Instance (infer (α := Empty) [] (.last (groupView (n := n) (Key := Key) endValue group)))
      Empty.elim (groupType group, emptyRow) := by
  unfold groupView groupType
  apply projectPair_infer
  let unit := Comp.pure (Model n Key) (.base .unit)
  let items := orderedType (n := n) (Key := Key)
    (fun _ => .pair (.base .unit) (.base .unit)) group.2
  refine (closed_exact _ _).mpr ?_
  apply RecursiveEffects.Typing.pair (a := unit) (b := Comp.pure (Model n Key) items)
  · exact .lit ⟨.refl _, fun _ h => h⟩
  · apply (closed_exact _ _).mp
    apply orderedMap_infer
    intro entry _
    refine (closed_exact _ _).mpr ?_
    apply RecursiveEffects.Typing.pair (a := unit) (b := unit)
    · exact .lit ⟨.refl _, fun _ h => h⟩
    · exact .lit ⟨.refl _, fun _ h => h⟩
    · exact ⟨.refl _, fun _ h => h.elim id id⟩
  · exact ⟨.refl _, fun _ h => h.elim id id⟩

private theorem groupView_values (endValue : Atom) (group : Atom × List (Atom × Atom)) :
    ∃ value, eval Env.nil (groupView (n := n) (Key := Key) endValue group) = .pure value ∧
      readGroup group value = group := by
  have parsed := orderedMap_values (n := n) (Key := Key)
    (fun _ : Atom × Atom => .pair .atom .atom) endValue
    (fun entry => .pair (.lit entry.1) (.lit entry.2)) (fun _ pair => (pair.1, pair.2))
    id group.2 (fun entry _ => ⟨entry, rfl, rfl⟩)
  obtain ⟨entries, run, read⟩ := parsed
  refine ⟨(group.1, entries), ?_, ?_⟩
  · unfold groupView
    erw [projectPair_tree]
    simp only [eval, run, Computation.bind]
    rfl
  · exact congrArg (Prod.mk group.1) (read.trans (List.map_id group.2))

/-- The finite observation of mapping the two-field projection has a
pure instance and returns all nested contents, in order. This applies
also to empty groups, repeated keys and unequal inner lengths. -/
theorem nestedProjection (endValue : Atom) (groups : List (Atom × List (Atom × Atom))) :
    let view := orderedMap groupLayout endValue (groupView (n := n) (Key := Key) endValue) groups
    Instance (infer (α := Empty) [] (.last view)) Empty.elim
        (orderedType groupType groups, emptyRow) ∧
      ∃ value, eval Env.nil view = .pure value ∧
        readOrdered groupLayout readGroup groups value = groups := by
  refine ⟨orderedMap_infer _ _ _ _ _ _ (fun x _ => groupView_typed endValue x), ?_⟩
  have results := orderedMap_values (n := n) (Key := Key) groupLayout endValue
    (groupView endValue) readGroup id groups (fun x _ => groupView_values endValue x)
  simpa only [List.map_id] using results

end OrderedProjection

namespace UnaryRole

/-- An entry in the frozen visible table of a single role method.
The constructor ID is retained before atom erasure. -/
structure Entry where
  receiver : Nat
  declaration : Nat
  deriving DecidableEq

def Entry.impl (role : Nat) (entry : Entry) : Roles.Impl :=
  ⟨role, [.app entry.receiver []], [], entry.declaration⟩

def demand (role actual : Nat) : Roles.Goal := ⟨role, [.app actual []]⟩

def heads (role actual : Nat) (visible : List Entry) :=
  Roles.candidates (visible.map (Entry.impl role)) (demand role actual)

theorem table_wf (role : Nat) (visible : List Entry) :
    Roles.WellFormed (visible.map (Entry.impl role)) := by
  intro i mem
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp mem
  simp [Entry.impl, Roles.Impl.WellFormed]

theorem matches_exact (role actual : Nat) (entry : Entry) :
    Roles.Matches (Entry.impl role entry) (demand role actual) ↔ entry.receiver = actual := by
  constructor
  · rintro ⟨_, σ, same⟩
    change [Roles.Term.app entry.receiver []] = [.app actual []] at same
    simpa using same
  · intro eq
    exact ⟨rfl, Roles.Term.var, by simp [demand, Entry.impl, Roles.substArgs, Roles.Term.subst, eq]⟩

theorem mem_heads (role actual : Nat) (visible : List Entry) (i : Roles.Impl) :
    i ∈ heads role actual visible ↔
      ∃ key, ⟨actual, key⟩ ∈ visible ∧ Entry.impl role ⟨actual, key⟩ = i := by
  rw [heads, Roles.mem_candidates]
  constructor
  · rintro ⟨mem, matched⟩
    obtain ⟨⟨input, key⟩, seen, rfl⟩ := List.mem_map.mp mem
    have eq : input = actual := (matches_exact role actual _).mp matched
    subst input
    exact ⟨key, seen, rfl⟩
  · rintro ⟨key, seen, rfl⟩
    exact ⟨List.mem_map.mpr ⟨_, seen, rfl⟩, (matches_exact role actual _).mpr rfl⟩

/-- On concrete scalar heads without prerequisites the existing recursive
dictionary builder agrees with selecting one distinct implementation.
Equal heads from different declarations remain distinct. -/
theorem elaborate_select (role actual : Nat) (visible : List Entry) :
    RoleDictionaries.elaborate _ (table_wf role visible) (demand role actual) =
      match Methods.select (heads role actual visible) with
      | .missing => .noImpl
      | .unique i => .resolved (.node i [])
      | .ambiguous => .ambiguous := by
  cases eq : heads role actual visible with
  | nil =>
    exact (RoleDictionaries.elaborate_noImpl_iff ..).mpr (Roles.resolve_none _ _ _ eq)
  | cons i tail =>
    cases tail with
    | nil =>
      have member : i ∈ heads role actual visible := by simp [eq]
      obtain ⟨key, _, rfl⟩ := (mem_heads role actual visible i).mp member
      have only : Methods.select [Entry.impl role ⟨actual, key⟩] =
          .unique (Entry.impl role ⟨actual, key⟩) := by
        simp [Methods.select, Methods.AllEqual]
      rw [only]
      apply (RoleDictionaries.elaborate_success_iff ..).mpr
      exact ⟨.impl _ eq (fun _ h => nomatch h), rfl⟩
    | cons j rest =>
      have different : i ≠ j := by
        have nodup : (heads role actual visible).Nodup := Roles.candidates_nodup _ _
        rw [eq] at nodup
        exact fun same => (List.nodup_cons.mp nodup).1 (by simp [same])
      have many : Methods.select (i :: j :: rest) = .ambiguous :=
        (Methods.select_ambiguous_iff _).mpr ⟨i, by simp, j, by simp, different⟩
      rw [many]
      exact (RoleDictionaries.elaborate_ambiguous_iff ..).mpr
        (Roles.resolve_many _ _ _ _ _ _ eq)

/-- Candidate order, repeated imports and declarations at other receiver
types cannot alter the selected plan or the kind of failure. -/
theorem elaborate_ext (role actual : Nat) (visible other : List Entry)
    (same : ∀ k, ⟨actual, k⟩ ∈ visible ↔ ⟨actual, k⟩ ∈ other) :
    RoleDictionaries.elaborate _ (table_wf role visible) (demand role actual) =
      RoleDictionaries.elaborate _ (table_wf role other) (demand role actual) := by
  have selected : Methods.select (heads role actual visible) =
      Methods.select (heads role actual other) := by
    apply Methods.select_ext
    intro i
    simp only [mem_heads, same]
  rw [elaborate_select, elaborate_select, selected]

inductive Diagnostic where
  | missing (receiver : Nat)
  | ambiguous (receiver : Nat) (matching : List Roles.Impl)

variable (role actual : Nat) (visible : List Entry) (receiver : Expr n Key Atom [] .atom)
    (body : Nat → Expr n Key Atom [.atom] s)

/-- The role and method are already fixed. Resolve the caller's dictionary
on the input only. Then infer the actual receiver and selected body as a
single ordinary binding. An inferred scheme still needs a valid instance. -/
def inferCall : Except Diagnostic (Roles.Impl × Scheme Key (Fin n) Empty) :=
  match RoleDictionaries.elaborate _ (table_wf role visible) (demand role actual) with
  | .noImpl => .error (.missing actual)
  | .ambiguous => .error (.ambiguous actual (heads role actual visible))
  | .resolved (.node i _) => .ok (i, infer [] (.last (.letE receiver (body i.key))))

private theorem inferCall_select :
    inferCall role actual visible receiver body =
      match Methods.select (heads role actual visible) with
      | .missing => .error (.missing actual)
      | .ambiguous => .error (.ambiguous actual (heads role actual visible))
      | .unique i => .ok (i, infer [] (.last (.letE receiver (body i.key)))) := by
  unfold inferCall
  rw [elaborate_select]
  cases Methods.select (heads role actual visible) <;> rfl

theorem missing_iff (reported : Nat) :
    inferCall role actual visible receiver body = .error (.missing reported) ↔
      actual = reported ∧ ∀ k, ⟨actual, k⟩ ∉ visible := by
  have h : Methods.select (heads role actual visible) = .missing ↔
      ∀ k, ⟨actual, k⟩ ∉ visible := by
    rw [Methods.select_missing_iff]
    constructor
    · intro absent k mem
      exact absent _ ((mem_heads ..).mpr ⟨k, mem, rfl⟩)
    · intro absent i mem
      obtain ⟨key, seen, _⟩ := (mem_heads ..).mp mem
      exact absent key seen
  rw [inferCall_select, ← h]
  cases Methods.select (heads role actual visible) <;> simp

/-- The diagnostic preserves every matching declaration. Two imports of
a single declaration are not two different candidate identities. -/
theorem ambiguous_iff (reported : Nat) (matching : List Roles.Impl) :
    inferCall role actual visible receiver body = .error (.ambiguous reported matching) ↔
      actual = reported ∧ heads role actual visible = matching ∧
        ∃ i j, ⟨actual, i⟩ ∈ visible ∧ ⟨actual, j⟩ ∈ visible ∧ i ≠ j := by
  have h : Methods.select (heads role actual visible) = .ambiguous ↔
      ∃ i j, ⟨actual, i⟩ ∈ visible ∧ ⟨actual, j⟩ ∈ visible ∧ i ≠ j := by
    rw [Methods.select_ambiguous_iff]
    constructor
    · rintro ⟨i, left, j, right, distinct⟩
      obtain ⟨a, seenA, rfl⟩ := (mem_heads ..).mp left
      obtain ⟨b, seenB, rfl⟩ := (mem_heads ..).mp right
      exact ⟨a, b, seenA, seenB, fun eq => distinct (by rw [eq])⟩
    · rintro ⟨i, j, left, right, distinct⟩
      exact ⟨_, (mem_heads ..).mpr ⟨i, left, rfl⟩, _, (mem_heads ..).mpr ⟨j, right, rfl⟩,
        fun eq => distinct (congrArg Roles.Impl.key eq)⟩
  rw [inferCall_select, ← h]
  cases Methods.select (heads role actual visible) <;> simp

theorem selected_iff (i : Roles.Impl) (scheme : Scheme Key (Fin n) Empty) :
    inferCall role actual visible receiver body = .ok (i, scheme) ↔
      Methods.Unique (heads role actual visible) i ∧
        infer [] (.last (.letE receiver (body i.key))) = scheme := by
  rw [inferCall_select, ← Methods.select_unique_iff]
  cases Methods.select (heads role actual visible) with
  | missing | ambiguous => simp
  | unique j =>
    simp only [Except.ok.injEq, Prod.mk.injEq, Methods.Selection.unique.injEq]
    exact and_congr_right (fun same => by rw [same])

theorem call_exact (i : Roles.Impl) (result : CoreComp n Key) :
    (∃ scheme, inferCall role actual visible receiver body = .ok (i, scheme) ∧
      Instance scheme Empty.elim result) ↔
    Methods.Unique (heads role actual visible) i ∧
      CoreTyping [] (erase (.letE receiver (body i.key))) result := by
  constructor
  · rintro ⟨scheme, selected, typed⟩
    obtain ⟨unique, rfl⟩ := (selected_iff ..).mp selected
    exact ⟨unique, (closed_exact _ _).mp typed⟩
  · rintro ⟨unique, typed⟩
    exact ⟨_, (selected_iff ..).mpr ⟨unique, rfl⟩, (closed_exact _ _).mpr typed⟩

theorem call_sound (i : Roles.Impl) (scheme : Scheme Key (Fin n) Empty)
    (result : CoreComp n Key)
    (selected : inferCall role actual visible receiver body = .ok (i, scheme))
    (typed : Instance scheme Empty.elim result) :
    ⟨actual, i.key⟩ ∈ visible ∧
    (∀ k, ⟨actual, k⟩ ∈ visible → k = i.key) ∧
    ∀ depth, SafePrefix result depth
      ((eval Env.nil receiver).bind (fun v => eval (Env.cons (.pure v) Env.nil) (body i.key))) := by
  obtain ⟨⟨present, unique⟩, rfl⟩ := (selected_iff ..).mp selected
  obtain ⟨key, seen, rfl⟩ := (mem_heads ..).mp present
  refine ⟨seen, fun k h => ?_, fun depth => ?_⟩
  · exact congrArg Roles.Impl.key (unique _ ((mem_heads ..).mpr ⟨k, h, rfl⟩))
  · exact sound (α := Empty) [] _ Empty.elim result Env.nil depth typed
      ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩

theorem unique_iff (key : Nat) :
    Methods.Unique (heads role actual visible) (Entry.impl role ⟨actual, key⟩) ↔
      ⟨actual, key⟩ ∈ visible ∧ ∀ k, ⟨actual, k⟩ ∈ visible → k = key := by
  constructor
  · rintro ⟨present, only⟩
    obtain ⟨k, seen, eq⟩ := (mem_heads ..).mp present
    have same : k = key := congrArg Roles.Impl.key eq
    subst k
    exact ⟨seen, fun _ mem => congrArg Roles.Impl.key (only _ ((mem_heads ..).mpr ⟨_, mem, rfl⟩))⟩
  · rintro ⟨seen, only⟩
    refine ⟨(mem_heads ..).mpr ⟨key, seen, rfl⟩, ?_⟩
    intro i mem
    obtain ⟨k, present, rfl⟩ := (mem_heads ..).mp mem
    rw [only k present]

/-- The method signature is an upper bound checked against the selected
body. The receiver's own effects are added at the call. Neither bound
is used to break a tie between declarations. -/
theorem call_at_signature (key : Nat) (e : SetRow n Key) (signature : CoreComp n Key)
    (seen : ⟨actual, key⟩ ∈ visible) (only : ∀ k, ⟨actual, k⟩ ∈ visible → k = key)
    (source : Instance (infer (α := Empty) [] (.last receiver)) Empty.elim (.base .unit, e))
    (checked : CoreTyping [.mono (.base .unit, emptyRow)] (erase (body key)) signature) :
    ∃ scheme,
      inferCall role actual visible receiver body = .ok (Entry.impl role ⟨actual, key⟩, scheme) ∧
      Instance scheme Empty.elim (signature.1, InfiniteRowHygiene.joinRow e signature.2) := by
  apply (call_exact ..).mpr
  refine ⟨(unique_iff ..).mpr ⟨seen, only⟩, ?_⟩
  exact .letComputed ((closed_exact _ _).mp source) checked ⟨.refl _, fun _ h => h⟩

/-- A literal receiver and constant method implementations, as in
the two Y2 diagnostics. With exactly one matching declaration the chosen
body returns its own value at the pure signature. -/
theorem constant_method (key : Nat) (literal : Atom) (value : Nat → Atom)
    (seen : ⟨actual, key⟩ ∈ visible) (only : ∀ k, ⟨actual, k⟩ ∈ visible → k = key) :
    ∃ i scheme,
      inferCall (n := n) (Key := Key) role actual visible (.lit literal)
        (fun k => .lit (value k)) = .ok (i, scheme) ∧
      i.key = key ∧ Instance scheme Empty.elim (.base .unit, emptyRow) ∧
      eval (n := n) (Key := Key) Env.nil
        (.letE (.lit literal) (.lit (value i.key))) = .pure (value key) := by
  obtain ⟨scheme, found, typed⟩ := call_at_signature (n := n) (Key := Key)
    role actual visible (.lit literal) (fun k => .lit (value k)) key emptyRow
    (.base .unit, emptyRow) seen only ((closed_exact _ _).mpr (.lit ⟨.refl _, fun _ h => h⟩))
    (.lit ⟨.refl _, fun _ h => h⟩)
  refine ⟨_, scheme, found, rfl, ?_, rfl⟩
  rw [empty_join] at typed
  exact typed

end UnaryRole

end Yulang.UnifiedInference
