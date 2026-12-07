import Yulang.I143DenseClauses679
import Yulang.CommonEffectTypeNormalisation
import Yulang.CommonEffectUniversalArms
import Yulang.CommonRigidHeadInspection

/-! A literal matching-head step. In particular an arrow-to-arrow
comparison does not need a general rigid worklist to discover that
its argument is checked in reverse and its two rows separately. -/
namespace Yulang.I143.C680.CompareHeads

open Core.PresenceGeneration (TyTerm RowTerm)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation)
open CommonEffectTypeNormalisation (subtype_top bottom_subtype inter_upper_iff)
open CommonEffectUniversalArms (union_le_iff)

variable {α : Type} {scopes : Nat}
local notation "Expr" => Core.PresenceGeneration.Formula α

def splitHeads (left right : TyTerm α) : Expr :=
  match left,right with
  | .bottom,_ | _,.top => .top
  | .base _,.bottom => .bot
  | .arrow l li m lo,.arrow r ri n ro =>
    .and (.tyLe r l) (.and (.rowLe ri li) (.and (.tyLe m n) (.rowLe lo ro)))
  | .pair l m,.pair r n => .and (.tyLe l r) (.tyLe m n)
  | .union l m,t => .and (.tyLe l t) (.tyLe m t)
  | t,.inter l m => .and (.tyLe t l) (.tyLe t m)
  | l,r => .tyLe l r

theorem splitHeads_exact (left right : TyTerm α) (e : α → Computation) :
    (splitHeads left right).Holds Common.model e ↔
      Common.Subtype (left.eval Common.model e) (right.eval Common.model e) := by
  unfold splitHeads
  split
  next => exact iff_of_true True.intro (bottom_subtype _)
  next => exact iff_of_true True.intro (subtype_top _)
  next b =>
    change False ↔ Common.Subtype (.base b) .bottom
    exact ⟨False.elim,CommonRigidHeadInspection.rigid_mismatch rfl rfl
      (by intro x; cases x) (by decide) (by intro x; cases x)⟩
  next => exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).symm
  next => exact (Common.common_pair_iff _ _ _ _).symm
  next => exact (union_le_iff _ _ _).symm
  next => exact (inter_upper_iff _ _ _).symm
  next => rfl

def compare [DecidableEq α] (left right : TyTerm α) : Expr :=
  if left = right then .top else splitHeads left right

theorem compare_exact [DecidableEq α] (left right : TyTerm α) (e : α → Computation) :
    (compare left right).Holds Common.model e ↔
      Common.Subtype (left.eval Common.model e) (right.eval Common.model e) := by
  unfold compare
  split
  next eq =>
    cases eq
    exact iff_of_true True.intro (Common.subtype_refl _)
  next => exact splitHeads_exact left right e

def core : {α : Type} → [DecidableEq α] → Core.PresenceGeneration.Formula α →
    Core.PresenceGeneration.Formula α
  | _, _, .tyLe l r => compare l r
  | _, _, .and l r => .and (core l) (core r)
  | _, _, .or l r => .or (core l) (core r)
  | _, _, .existsSlot l => .existsSlot (core l)
  | _, _, f => f

theorem core_exact : {α : Type} → (d : DecidableEq α) → (f : Core.PresenceGeneration.Formula α) →
    (e : α → Computation) → (@core α d f).Holds Common.model e ↔ f.Holds Common.model e
  | _, d, .tyLe l r, e => @compare_exact _ d l r e
  | _, d, .and l r, e => and_congr (core_exact d l e) (core_exact d r e)
  | _, d, .or l r, e => or_congr (core_exact d l e) (core_exact d r e)
  | _, d, .existsSlot l, e => by
    letI := d
    exact exists_congr (fun _ => core_exact inferInstance l _)
  | _, _, .top, _ | _, _, .bot, _ | _, _, .rowLe .., _ => Iff.rfl

def pass : {β : Type} → [DecidableEq β] → Formula scopes β → Formula scopes β
  | _, _, .core a => .core (core a)
  | _, _, .rowLe a b => .rowLe a b
  | _, _, .and a b => .and (pass a) (pass b)
  | _, _, .or a b => .or (pass a) (pass b)
  | _, _, .existsSlot a => .existsSlot (pass a)
  | _, _, .existsTypes n a => .existsTypes n (pass a)
  | _, _, .forallTypes n a => .forallTypes n (pass a)

theorem pass_exact : {β : Type} → (d : DecidableEq β) → (f : Formula scopes β) →
    (e : β → Computation) → (@pass scopes β d f).Holds e ↔ f.Holds e
  | _, d, .core a, e => core_exact d a e
  | _, _, .rowLe .., _ => Iff.rfl
  | _, d, .and a b, e => and_congr (pass_exact d a e) (pass_exact d b e)
  | _, d, .or a b, e => or_congr (pass_exact d a e) (pass_exact d b e)
  | _, d, .existsSlot a, e => by
    letI := d
    exact exists_congr (fun _ => pass_exact inferInstance a _)
  | _, d, .existsTypes _ a, e => by
    letI := d
    exact exists_congr (fun _ => pass_exact inferInstance a _)
  | _, d, .forallTypes _ a, e => by
    letI := d
    exact forall_congr' fun _ => pass_exact inferInstance a _

end Yulang.I143.C680.CompareHeads
