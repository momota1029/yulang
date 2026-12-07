import Yulang.I143PairTreeExtrema678
import Yulang.I143MixedFactor678

/-! Checked syntax for nested ordered pairs. This is an independent
component for a future resume entry. It deliberately is not imported
into (or executed by) the frozen C678 scoped trial. -/
namespace Yulang.I143.C678.PairTreeMatcher

open Core.PresenceGeneration (TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open PairTreeExtrema (CapturedTree)
open MixedFactor (View EnvAgrees isRigid lowerTy lowerRow)

variable {α β : Type}

inductive Tree (α : Type) where
  | payload
  | continuation (incoming : RowTerm α) (result : TyTerm α) (outgoing : RowTerm α)
  | fixed (type : TyTerm α)
  | pair (left right : Tree α)

def Tree.interpret (e : α → Computation) : Tree α → CapturedTree
  | .payload => .rigidPayload
  | .continuation incoming result outgoing =>
    .continuation (incoming.eval Common.model e) (outgoing.eval Common.model e) (result.eval Common.model e)
  | .fixed t => .fixed (t.eval Common.model e)
  | .pair a b => .orderedPair (a.interpret e) (b.interpret e)

def Tree.maxSyntax : Tree α → TyTerm α
  | .payload => .top
  | .continuation incoming result outgoing => .arrow .bottom incoming result outgoing
  | .fixed t => t
  | .pair a b => .pair a.maxSyntax b.maxSyntax

theorem Tree.max_exact (t : Tree α) (e : α → Computation) :
    t.maxSyntax.eval Common.model e = (t.interpret e).toTree.maximum := by
  induction t with
  | payload | continuation | fixed => rfl
  | pair a b ha hb =>
    change Common.pair (a.maxSyntax.eval Common.model e) (b.maxSyntax.eval Common.model e) =
      Common.pair (a.interpret e).toTree.maximum (b.interpret e).toTree.maximum
    rw [ha,hb]

/-- Only the two active leaves or recursively verified outer captures are
accepted. An arrow row/result that uses an inner existential is rejected. -/
def check (v : View β α) : TyTerm β → Option (Tree α)
  | .var n => if isRigid v n then some .payload else (lowerTy v (.var n)).map .fixed
  | .arrow (.var n) incoming result outgoing =>
    if isRigid v n then
      (lowerRow v incoming).bind fun ri =>
      (lowerTy v result).bind fun b =>
      (lowerRow v outgoing).map fun ro => .continuation ri b ro
    else none
  | .pair a b => (check v a).bind fun l => (check v b).map (.pair l)
  | t => (lowerTy v t).map .fixed

private theorem fixed_exact (v : View β α) (actual : β → Computation) (e : α → Computation)
    (a : Common.Ty) (agrees : EnvAgrees v actual e a) (term : TyTerm β) (t : Tree α)
    (yes : (lowerTy v term).map Tree.fixed = some t) :
    (t.interpret e).toTree.eval a = term.eval Common.model actual := by
  obtain ⟨fixed,h,rfl⟩ := Option.map_eq_some_iff.mp yes
  exact MixedFactor.lowerTy_exact v actual e a agrees term fixed h

theorem check_exact (v : View β α) (actual : β → Computation) (e : α → Computation)
    (a : Common.Ty) (agrees : EnvAgrees v actual e a) (term : TyTerm β) (t : Tree α)
    (yes : check v term = some t) :
    (t.interpret e).toTree.eval a = term.eval Common.model actual := by
  induction term generalizing t
  case var n =>
    unfold check at yes
    split at yes
    next hh =>
      obtain rfl := Option.some.inj yes
      exact (MixedFactor.rigid_exact _ _ _ _ agrees _ hh).symm
    next => exact fixed_exact _ _ _ _ agrees _ _ yes
  case pair l r hl hr =>
    simp only [check,Option.bind_eq_some_iff,Option.map_eq_some_iff] at yes
    obtain ⟨x,hx,y,hy,rfl⟩ := yes
    change Common.pair ((x.interpret e).toTree.eval a) ((y.interpret e).toTree.eval a) =
      Common.pair (l.eval Common.model actual) (r.eval Common.model actual)
    rw [hl _ hx,hr _ hy]
  case arrow input incoming result outgoing _ _ =>
    cases input <;> simp only [check,lowerTy,Option.map_none] at yes
    case var n _ =>
      split at yes
      next active =>
        simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff] at yes
        obtain ⟨ri,hri,b,hb,ro,hro,rfl⟩ := yes
        change Common.arrow a (ri.eval Common.model e) (b.eval Common.model e) (ro.eval Common.model e) =
          Common.arrow (actual n).1 (incoming.eval Common.model actual)
            (result.eval Common.model actual) (outgoing.eval Common.model actual)
        rw [MixedFactor.rigid_exact _ _ _ _ agrees _ active,
          MixedFactor.lowerRow_exact _ _ _ _ agrees _ _ hri,
          MixedFactor.lowerTy_exact _ _ _ _ agrees _ _ hb,
          MixedFactor.lowerRow_exact _ _ _ _ agrees _ _ hro]
      next => contradiction
    all_goals contradiction
  all_goals exact fixed_exact _ _ _ _ agrees _ _ yes

/-- The future residual check can export this exact symbolic tree instead
of enumerating tests or hard-coding a pair orientation. -/
theorem universal_exact (v : View β α) (actual : Common.Ty → β → Computation)
    (e : α → Computation) (agrees : ∀ a, EnvAgrees v (actual a) e a)
    (term : TyTerm β) (t : Tree α) (yes : check v term = some t) (out : Common.Ty) :
    (∀ a, Common.Subtype (term.eval Common.model (actual a)) out) ↔
      Common.Subtype (t.maxSyntax.eval Common.model e) out := by
  rw [Tree.max_exact]
  refine (forall_congr' (fun a => ?_)).trans ((t.interpret e).toTree.universal out)
  rw [check_exact _ _ _ _ (agrees a) _ _ yes]

end Yulang.I143.C678.PairTreeMatcher
