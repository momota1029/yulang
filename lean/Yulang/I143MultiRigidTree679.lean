import Yulang.I143JoinTrees679
import Yulang.I143MeetExtrema679
import Yulang.I143MixedFactor678

/-! A checked finite join tree under an arbitrary finite telescope of
rigid type variables. Leaves retain their actual binder indices. -/
namespace Yulang.I143.C679.MultiRigidTree

open Common (Ty Subtype pair arrow)
open Core.PresenceGeneration (TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.I143.C678

variable {n : Nat} {α β : Type}

abbrev View (n : Nat) (β α : Type) := β → Option (α ⊕ Fin n)

def Agrees (v : View n β α) (actual : β → Computation)
    (env : α → Computation) (ls : Fin n → Ty) : Prop :=
  ∀ x s, v x = some s → actual x = localEnv env ls s

def captured (v : View n β α) : MixedFactor.View β α := fun x =>
  match v x with
  | some (.inl a) => some (.inl a)
  | _ => none

theorem captured_agrees (v : View n β α) (actual : β → Computation)
    (env : α → Computation) (ls : Fin n → Ty) (h : Agrees v actual env ls) :
    MixedFactor.EnvAgrees (captured v) actual env .top := by
  intro x s hx
  unfold captured at hx
  split at hx
  next a ha =>
    cases hx
    exact h _ _ ha
  next => contradiction

def active (v : View n β α) (x : β) : Option (Fin n) :=
  match v x with
  | some (.inr j) => some j
  | _ => none

theorem active_exact (v : View n β α) (actual : β → Computation)
    (env : α → Computation) (ls : Fin n → Ty) (h : Agrees v actual env ls)
    (x : β) (j : Fin n) (e : active v x = some j) : (actual x).1 = ls j := by
  unfold active at e
  split at e
  next k hk =>
    cases e
    exact congrArg Prod.fst (h _ _ hk)
  next => contradiction

/-- Strictly covariant domain syntax before placing it contravariantly
in a continuation. In particular, a response pair preserves both indices. -/
inductive Domain (n : Nat) (α : Type) where
  | localType (j : Fin n)
  | fixed (type : TyTerm α)
  | pair (left right : Domain n α)
  | arrowAxes (input output : Fin n) (incoming outgoing : RowTerm α)

def Domain.eval (e : α → Computation) (ls : Fin n → Ty) : Domain n α → Ty
  | .localType j => ls j
  | .fixed t => t.eval Common.model e
  | .pair x y => Common.pair (x.eval e ls) (y.eval e ls)
  | .arrowAxes a b ri ro => arrow (ls a) (ri.eval Common.model e) (ls b) (ro.eval Common.model e)

def Domain.minimum : Domain n α → TyTerm α
  | .localType _ => .bottom
  | .fixed t => t
  | .pair x y => .pair x.minimum y.minimum
  | .arrowAxes _ _ ri ro => .arrow .top ri .bottom ro

theorem Domain.min_below (d : Domain n α) (e : α → Computation) (ls : Fin n → Ty) :
    Subtype (d.minimum.eval Common.model e) (d.eval e ls) := by
  induction d with
  | localType => exact CommonEffectTypeNormalisation.bottom_subtype _
  | fixed => exact Common.subtype_refl _
  | pair a b ha hb => exact (Common.common_pair_iff _ _ _ _).mpr ⟨ha,hb⟩
  | arrowAxes a b ri ro =>
    exact ArrowJoin.arrow_mono _ _ (CommonEffectTypeNormalisation.subtype_top _)
      (CommonEffectTypeNormalisation.bottom_subtype _)

theorem Domain.meet_exact (d : Domain n α) (e : α → Computation) :
    Common.Equivalent (.inter (d.eval e (fun _ => .top)) (d.eval e (fun _ => .bottom)))
      (d.minimum.eval Common.model e) := by
  induction d with
  | localType => exact MeetExtrema.top_bottom
  | fixed => exact MeetExtrema.inter_refl _
  | pair a b ha hb =>
    exact Common.equivalent_trans (MeetExtrema.pair_group _ _ _ _)
      ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨ha.1,hb.1⟩,
        (Common.common_pair_iff _ _ _ _).mpr ⟨ha.2,hb.2⟩⟩
  | arrowAxes a b ri ro => exact MeetExtrema.inner_extrema_meet _ _

def extremeSet (n : Nat) : List (Fin n → Ty) := [fun _ => .top,fun _ => .bottom]

theorem Domain.greatest (d : Domain n α) (e : α → Computation) (candidate : Ty)
    (lower : ∀ i ∈ extremeSet n, Subtype candidate (d.eval e i)) :
    Subtype candidate (d.minimum.eval Common.model e) :=
  Common.subtype_trans ((CommonEffectTypeNormalisation.inter_upper_iff _ _ _).mpr
    ⟨lower _ (by simp [extremeSet]),lower _ (by simp [extremeSet])⟩) (d.meet_exact e).1

def domain (v : View n β α) : TyTerm β → Option (Domain n α)
  | .var x =>
    match active v x with
    | some j => some (.localType j)
    | none => (MixedFactor.lowerTy (captured v) (.var x)).map .fixed
  | .pair a b => (domain v a).bind fun l => (domain v b).map (.pair l)
  | .arrow (.var x) ri (.var y) ro =>
    (active v x).bind fun a =>
      (active v y).bind fun b =>
        (MixedFactor.lowerRow (captured v) ri).bind fun ri' =>
          (MixedFactor.lowerRow (captured v) ro).map fun ro' => .arrowAxes a b ri' ro'
  | x => (MixedFactor.lowerTy (captured v) x).map .fixed

private theorem fixed_domain_exact (v : View n β α) (actual : β → Computation)
    (e : α → Computation) (ls : Fin n → Ty) (h : Agrees v actual e ls)
    (x : TyTerm β) (d : Domain n α)
    (yes : (MixedFactor.lowerTy (captured v) x).map Domain.fixed = some d) :
    d.eval e ls = x.eval Common.model actual := by
  obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp yes
  exact MixedFactor.lowerTy_exact _ _ _ _ (captured_agrees _ _ _ _ h) _ _ hf

theorem domain_exact (v : View n β α) (actual : β → Computation)
    (e : α → Computation) (ls : Fin n → Ty) (h : Agrees v actual e ls)
    (x : TyTerm β) (d : Domain n α) (yes : domain v x = some d) :
    d.eval e ls = x.eval Common.model actual := by
  induction x generalizing d
  case var x =>
    unfold domain at yes
    split at yes
    next j hj =>
      obtain rfl := Option.some.inj yes
      exact (active_exact _ _ _ _ h _ _ hj).symm
    next => exact fixed_domain_exact _ _ _ _ h _ _ yes
  case pair a b ha hb =>
    simp only [domain,Option.bind_eq_some_iff,Option.map_eq_some_iff] at yes
    obtain ⟨l,hl,r,hr,rfl⟩ := yes
    change Common.pair (l.eval e ls) (r.eval e ls) = Common.pair
      (a.eval Common.model actual) (b.eval Common.model actual)
    rw [ha _ hl,hb _ hr]
  case arrow x ri y ro _ _ =>
    cases x <;> cases y <;> simp only [domain,MixedFactor.lowerTy,Option.map_none] at yes
    case var.var =>
      simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff] at yes
      obtain ⟨a,ha,b,hb,ri',hi,ro',ho,rfl⟩ := yes
      have cap := captured_agrees _ _ _ _ h
      simp only [Domain.eval,TyTerm.eval, active_exact _ _ _ _ h _ _ ha,
        active_exact _ _ _ _ h _ _ hb, MixedFactor.lowerRow_exact _ _ _ _ cap _ _ hi,
        MixedFactor.lowerRow_exact _ _ _ _ cap _ _ ho]
      rfl
    all_goals contradiction
  all_goals exact fixed_domain_exact _ _ _ _ h _ _ yes

inductive Tree (n : Nat) (α : Type) where
  | payload (j : Fin n)
  | continuation (dom : Domain n α) (incoming : RowTerm α) (result : Tree n α) (outgoing : RowTerm α)
  | fixed (type : TyTerm α)
  | fork (left right : Tree n α)
  | union (left right : Tree n α)
  | record (label : Nat) (head tail : Tree n α)
  | required (label : Nat) (payload : Tree n α)
  | variant (label : Nat) (payload : Tree n α)
  | defaultEmpty (label : Nat) (payload : Tree n α)

def Tree.interpret (e : α → Computation) : Tree n α → JoinTrees.Tree (Fin n → Ty)
  | .payload j => .leaf (fun ls => ls j) (fun _ => .top) (fun _ =>
      CommonEffectTypeNormalisation.subtype_top _)
  | .continuation d incoming result outgoing =>
    .arrow (d.eval e) (d.minimum.eval Common.model e) (extremeSet n) (d.min_below e) (d.greatest e)
      (incoming.eval Common.model e) (outgoing.eval Common.model e) (result.interpret e)
  | .fixed t => .leaf (fun _ => t.eval Common.model e) (fun _ => .top)
      (fun _ => Common.subtype_refl _)
  | .fork a b => .binary .pair (a.interpret e) (b.interpret e)
  | .union a b => .binary .union (a.interpret e) (b.interpret e)
  | .record l a b => .binary (.record l) (a.interpret e) (b.interpret e)
  | .required l a => .unary (.required l) (a.interpret e)
  | .variant l a => .unary (.variant l) (a.interpret e)
  | .defaultEmpty l a => .unary (.defaultEmpty l) (a.interpret e)

def Tree.maxSyntax : Tree n α → TyTerm α
  | .payload _ => .top
  | .continuation d ri b ro => .arrow d.minimum ri b.maxSyntax ro
  | .fixed t => t
  | .fork a b => .pair a.maxSyntax b.maxSyntax
  | .union a b => .union a.maxSyntax b.maxSyntax
  | .record l a b => .record l a.maxSyntax b.maxSyntax
  | .required l a => .required l a.maxSyntax
  | .variant l a => .variant l a.maxSyntax
  | .defaultEmpty l a => .recordDefault l .exactEmpty a.maxSyntax

theorem Tree.max_exact (t : Tree n α) (e : α → Computation) :
    t.maxSyntax.eval Common.model e = (t.interpret e).maximum := by
  induction t with
  | payload | fixed => rfl
  | continuation d ri b ro hb =>
    change arrow (d.minimum.eval Common.model e) (ri.eval Common.model e)
      (b.maxSyntax.eval Common.model e) (ro.eval Common.model e) = _
    rw [hb]
    rfl
  | fork a b ha hb =>
    change pair (a.maxSyntax.eval Common.model e) (b.maxSyntax.eval Common.model e) =
      pair (a.interpret e).maximum (b.interpret e).maximum
    rw [ha,hb]
  | union a b ha hb =>
    change CommonSyntax.Layer.union (a.maxSyntax.eval Common.model e) (b.maxSyntax.eval Common.model e) =
      .union (a.interpret e).maximum (b.interpret e).maximum
    rw [ha,hb]
  | record l a b ha hb =>
    change Common.record l (a.maxSyntax.eval Common.model e) (b.maxSyntax.eval Common.model e) =
      Common.record l (a.interpret e).maximum (b.interpret e).maximum
    rw [ha,hb]
  | required l a ha =>
    change Common.required l (a.maxSyntax.eval Common.model e) = Common.required l (a.interpret e).maximum
    rw [ha]
  | variant l a ha =>
    change Common.variant l (a.maxSyntax.eval Common.model e) = Common.variant l (a.interpret e).maximum
    rw [ha]

  | defaultEmpty l a ha =>
    change Common.recordDefault l Common.exactEmpty (a.maxSyntax.eval Common.model e) =
      Common.recordDefault l Common.exactEmpty (a.interpret e).maximum
    rw [ha]

theorem Tree.indices_extrema (t : Tree n α) (e : α → Computation) :
    (t.interpret e).indices ⊆ [fun _ => .top, fun _ => .bottom] := by
  induction t with
  | payload | fixed =>
    intro i h
    simp [Tree.interpret, JoinTrees.Tree.indices] at h
    simp [h]
  | continuation _ _ _ _ ih =>
    intro i h
    cases List.mem_append.mp h with
    | inl found => exact found
    | inr member => exact ih member
  | fork l r hl hr | union l r hl hr | record _ l r hl hr =>
    intro i h
    exact (List.mem_append.mp h).elim (fun h => hl h) (fun h => hr h)
  | required _ a ha | variant _ a ha | defaultEmpty _ a ha => exact ha

theorem Tree.two_tests (t : Tree n α) (e : α → Computation) (out : Ty) :
    (∀ ls, Subtype ((t.interpret e).eval ls) out) ↔
      Subtype ((t.interpret e).eval (fun _ => .top)) out ∧
        Subtype ((t.interpret e).eval (fun _ => .bottom)) out := by
  constructor
  · intro h
    exact ⟨h _,h _⟩
  · rintro ⟨hi,lo⟩
    apply ((t.interpret e).universal out).mpr
    apply ((t.interpret e).finite_tests out).mp
    intro ls hls
    have h := t.indices_extrema e hls
    simp at h
    exact h.elim (fun h => h ▸ hi) (fun h => h ▸ lo)

def check (v : View n β α) : TyTerm β → Option (Tree n α)
  | .var x =>
    match active v x with
    | some j => some (.payload j)
    | none => (MixedFactor.lowerTy (captured v) (.var x)).map .fixed
  | .arrow a ri b ro =>
    (domain v a).bind fun d =>
      (MixedFactor.lowerRow (captured v) ri).bind fun ri' =>
      (check v b).bind fun b' =>
      (MixedFactor.lowerRow (captured v) ro).map fun ro' => .continuation d ri' b' ro'
  | .pair a b => (check v a).bind fun l => (check v b).map (.fork l)
  | .union a b => (check v a).bind fun l => (check v b).map (.union l)
  | .record k a b => (check v a).bind fun l => (check v b).map (.record k l)
  | .required k a => (check v a).map (.required k)
  | .variant k a => (check v a).map (.variant k)
  | .recordDefault k .exactEmpty a => (check v a).map (.defaultEmpty k)
  | .emptyRecord => some (.fixed .emptyRecord)
  | .exactEmpty => some (.fixed .exactEmpty)
  | x => (MixedFactor.lowerTy (captured v) x).map .fixed

private theorem fixed_exact (v : View n β α) (actual : β → Computation)
    (e : α → Computation) (ls : Fin n → Ty) (h : Agrees v actual e ls)
    (x : TyTerm β) (t : Tree n α)
    (yes : (MixedFactor.lowerTy (captured v) x).map Tree.fixed = some t) :
    (t.interpret e).eval ls = x.eval Common.model actual := by
  obtain ⟨fixed,hf,rfl⟩ := Option.map_eq_some_iff.mp yes
  exact MixedFactor.lowerTy_exact _ _ _ _ (captured_agrees _ _ _ _ h) _ _ hf

theorem check_exact (v : View n β α) (actual : β → Computation)
    (e : α → Computation) (ls : Fin n → Ty) (h : Agrees v actual e ls)
    (x : TyTerm β) (t : Tree n α) (yes : check v x = some t) :
    (t.interpret e).eval ls = x.eval Common.model actual := by
  induction x generalizing t
  case var x =>
    unfold check at yes
    split at yes
    next j hj =>
      obtain rfl := Option.some.inj yes
      exact (active_exact _ _ _ _ h _ _ hj).symm
    next => exact fixed_exact _ _ _ _ h _ _ yes
  case pair a b ha hb =>
    simp only [check,Option.bind_eq_some_iff,Option.map_eq_some_iff] at yes
    obtain ⟨l,hl,r,hr,rfl⟩ := yes
    change pair ((l.interpret e).eval ls) ((r.interpret e).eval ls) =
      pair (a.eval Common.model actual) (b.eval Common.model actual)
    rw [ha _ hl,hb _ hr]
  case union a b ha hb =>
    simp only [check,Option.bind_eq_some_iff,Option.map_eq_some_iff] at yes
    obtain ⟨l,hl,r,hr,rfl⟩ := yes
    change CommonSyntax.Layer.union ((l.interpret e).eval ls) ((r.interpret e).eval ls) =
      .union (a.eval Common.model actual) (b.eval Common.model actual)
    rw [ha _ hl,hb _ hr]
  case record k a b ha hb =>
    simp only [check,Option.bind_eq_some_iff,Option.map_eq_some_iff] at yes
    obtain ⟨l,hl,r,hr,rfl⟩ := yes
    change Common.record k ((l.interpret e).eval ls) ((r.interpret e).eval ls) =
      Common.record k (a.eval Common.model actual) (b.eval Common.model actual)
    rw [ha _ hl,hb _ hr]
  case required k a ha =>
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp yes
    change Common.required k ((l.interpret e).eval ls) = Common.required k (a.eval Common.model actual)
    rw [ha _ hl]
  case variant k a ha =>
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp yes
    change Common.variant k ((l.interpret e).eval ls) = Common.variant k (a.eval Common.model actual)
    rw [ha _ hl]
  case emptyRecord => obtain rfl := Option.some.inj yes; rfl
  case exactEmpty => obtain rfl := Option.some.inj yes; rfl
  case recordDefault k a b ha hb =>
    cases a <;> simp only [check,MixedFactor.lowerTy,Option.map_none] at yes
    case exactEmpty =>
      obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp yes
      change Common.recordDefault k Common.exactEmpty ((t.interpret e).eval ls) =
        Common.recordDefault k Common.exactEmpty (b.eval Common.model actual)
      rw [hb _ ht]
    all_goals contradiction
  case arrow a ri b ro _ ih =>
    simp only [check,Option.bind_eq_some_iff,Option.map_eq_some_iff] at yes
    obtain ⟨d,hd,ri',hi,b',hb,ro',ho,rfl⟩ := yes
    have cap := captured_agrees _ _ _ _ h
    change arrow (d.eval e ls) (ri'.eval Common.model e) ((b'.interpret e).eval ls)
      (ro'.eval Common.model e) = arrow (a.eval Common.model actual) (ri.eval Common.model actual)
        (b.eval Common.model actual) (ro.eval Common.model actual)
    rw [domain_exact _ _ _ _ h _ _ hd, MixedFactor.lowerRow_exact _ _ _ _ cap _ _ hi,
      ih _ hb,MixedFactor.lowerRow_exact _ _ _ _ cap _ _ ho]
  all_goals exact fixed_exact _ _ _ _ h _ _ yes

theorem universal_exact (v : View n β α) (actual : (Fin n → Ty) → β → Computation)
    (e : α → Computation) (h : ∀ ls, Agrees v (actual ls) e ls)
    (x : TyTerm β) (t : Tree n α) (checked : check v x = some t) (out : Ty) :
    (∀ ls, Subtype (x.eval Common.model (actual ls)) out) ↔
      Subtype (t.maxSyntax.eval Common.model e) out := by
  rw [Tree.max_exact]
  refine (forall_congr' (fun ls => ?_)).trans ((t.interpret e).universal out)
  rw [check_exact _ _ _ _ (h ls) _ _ checked]

end Yulang.I143.C679.MultiRigidTree
