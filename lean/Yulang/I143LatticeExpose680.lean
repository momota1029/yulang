import Yulang.I143AxesUpper680

/-! Expose universal conjunctions hidden in a core formula and in a
right intersection or a left union. This pass deliberately does not
peel off arrows, so the subsequent I-143 capture certificate can
still verify the whole alternating-arrow pattern. -/
namespace Yulang.I143.C680.LatticeExpose

open Core.PresenceGeneration (TyTerm)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation)
open CommonEffectTypeNormalisation (inter_upper_iff)
open CommonEffectUniversalArms (union_le_iff)

def rhs (l : TyTerm α) : TyTerm α → Formula s α
  | .inter r q => .and (rhs l r) (rhs l q)
  | r => .core (.tyLe l r)

theorem rhs_exact (l r : TyTerm α) (e : α → Computation) :
    (rhs (s := s) l r).Holds e ↔
      Common.Subtype (l.eval Common.model e) (r.eval Common.model e) := by
  induction r <;> try rfl
  case inter r q hr hq =>
    exact (and_congr hr hq).trans (inter_upper_iff _ _ _).symm

def comparison (r : TyTerm α) : TyTerm α → Formula s α
  | .union l q => .and (comparison r l) (comparison r q)
  | l => rhs l r

theorem comparison_exact (l r : TyTerm α) (e : α → Computation) :
    (comparison (s := s) r l).Holds e ↔
      Common.Subtype (l.eval Common.model e) (r.eval Common.model e) := by
  induction l <;> try exact rhs_exact _ _ _
  case union l q hl hq =>
    exact (and_congr hl hq).trans (union_le_iff _ _ _).symm

def liftCore : {α : Type} → Core.PresenceGeneration.Formula α → Formula s α
  | _, .tyLe l r => comparison r l
  | _, .and l r => .and (liftCore l) (liftCore r)
  | _, .or l r => .or (liftCore l) (liftCore r)
  | _, .existsSlot body => .existsSlot (liftCore body)
  | _, f => .core f

theorem liftCore_exact : {α : Type} → (f : Core.PresenceGeneration.Formula α) →
    (e : α → Computation) → (liftCore (s := s) f).Holds e ↔ f.Holds Common.model e
  | _, .tyLe l r, e => comparison_exact l r e
  | _, .and l r, e => and_congr (liftCore_exact l e) (liftCore_exact r e)
  | _, .or l r, e => or_congr (liftCore_exact l e) (liftCore_exact r e)
  | _, .existsSlot f, _ => exists_congr (fun _ => liftCore_exact f _)
  | _, .top, _ | _, .bot, _ | _, .rowLe .., _ => Iff.rfl

def pass : {α : Type} → Formula s α → Formula s α
  | _, .core f => liftCore f
  | _, .rowLe l r => .rowLe l r
  | _, .and l r => .and (pass l) (pass r)
  | _, .or l r => .or (pass l) (pass r)
  | _, .existsSlot body => .existsSlot (pass body)
  | _, .existsTypes n body => .existsTypes n (pass body)
  | _, .forallTypes n body => .forallTypes n (pass body)

theorem pass_exact : {α : Type} → (f : Formula s α) → (e : α → Computation) →
    (pass f).Holds e ↔ f.Holds e
  | _, .core f, e => liftCore_exact f e
  | _, .rowLe .., _ => Iff.rfl
  | _, .and l r,e => and_congr (pass_exact l e) (pass_exact r e)
  | _, .or l r,e => or_congr (pass_exact l e) (pass_exact r e)
  | _, .existsSlot f,_ => exists_congr (fun _ => pass_exact f _)
  | _, .existsTypes _ f,_ => exists_congr (fun _ => pass_exact f _)
  | _, .forallTypes _ f,_ => forall_congr' (fun _ => pass_exact f _)

def exposed [DecidableEq α] (f : Formula s α) : Formula s α :=
  AxesUpper.pass (pass f)

theorem exposed_exact [DecidableEq α] (f : Formula s α) (e : α → Computation) :
    (exposed f).Holds e ↔ f.Holds e :=
  (AxesUpper.pass_exact inferInstance _ e).trans (pass_exact f e)

end Yulang.I143.C680.LatticeExpose
