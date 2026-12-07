import Yulang.I143FamilyBundleGround689

/-! Three resolved arm forms in one checked symbolic tree. Source
recognition records the two declaration references even when they do
not yet agree. The interval and alias predicates are explicit, and
the payload contains no chosen valuation. -/
namespace Yulang.I143.C689.FamilyObligations
open Yulang.I143.C687
open Yulang.I143.C688
open Common (Ty Subtype)
open SymbolicEntry (Sites)
open SymbolicResidual (Alias)
open Yulang.I141.C675 (Resolved)
open Yulang.Inference (Base)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)

inductive Arm where
  | send
  | literal : Base → Arm
  | discard
  deriving DecidableEq

def Arm.author : Arm → Sites → Resolved 1
  | .send,a => SymbolicEntry.author a
  | .literal b,a => PendingInterval.author ⟨a,b⟩
  | .discard,a => PureArmEntry.author a

def code : Resolved 1 → Option (Sites × Arm)
  | .lam (.handler .all h (.request r (.lit .unit)) (.var 0) (.app (.var 1) (.var 2))) =>
      some (⟨r,h⟩,.send)
  | .lam (.handler .all h (.request r (.lit .unit)) (.var 0) (.app (.var 1) (.lit b))) =>
      some (⟨r,h⟩,.literal b)
  | .lam (.handler .all h (.request r (.lit .unit)) (.var 0) (.var 0)) =>
      some (⟨r,h⟩,.discard)
  | _ => none

theorem code_exact (t : Resolved 1) (a : Sites) (arm : Arm) :
    code t = some (a,arm) ↔ t = arm.author a := by
  constructor
  · intro got
    unfold code at got
    split at got <;> try contradiction
    all_goals
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj got)
      rfl
  · rintro rfl
    cases arm <;> cases a <;> rfl

structure Leaf (n : Nat) where
  refs : Alias n
  arm : Arm

def Leaf.source (x : Leaf n) : Resolved 1 := x.arm.author x.refs.sites

def Leaf.verified (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (x : Leaf n) : Prop :=
  t = x.source ∧
    table[x.refs.sites.request]? = some x.refs.request ∧
    table[x.refs.sites.handler]? = some x.refs.handler

def scanLeaf (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) : Option (Leaf n) :=
  match code t with
  | none => none
  | some (s,a) => match table[s.request]?, table[s.handler]? with
    | some x,some y => some ⟨⟨s,x,y⟩,a⟩
    | _,_ => none

theorem leaf_exact (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (x : Leaf n) :
    scanLeaf table t = some x ↔ x.verified table t := by
  constructor
  · intro yes
    cases read : code t with
    | none => simp [scanLeaf,read] at yes
    | some a =>
      obtain ⟨s,arm⟩ := a
      cases rq : table[s.request]? with
      | none => simp [scanLeaf,read,rq] at yes
      | some fr =>
        cases hd : table[s.handler]? with
        | none => simp [scanLeaf,read,rq,hd] at yes
        | some to =>
          simp [scanLeaf,read,rq,hd] at yes
          subst x
          exact ⟨(code_exact _ _ _).mp read,rq,hd⟩
  · intro ⟨form,rq,hd⟩
    have got := (code_exact _ _ _).mpr form
    simp only [scanLeaf,got,rq,hd]

inductive Plan (n : Nat) where
  | leaf : Leaf n → Plan n
  | pair : Plan n → Plan n → Plan n

inductive Checked (table : List (SymbolicCenter.Ref n)) : Resolved 1 → Plan n → Prop
  | leaf : Leaf.verified table t l → Checked table t (.leaf l)
  | pair : Checked table l a → Checked table r b → Checked table (.pair l r) (.pair a b)

def readPlan (table : List (SymbolicCenter.Ref n)) :
    (t : Resolved 1) → Option {p : Plan n // Checked table t p}
  | .pair l r => do
    let L ← readPlan table l
    let R ← readPlan table r
    some ⟨.pair L.val R.val,.pair L.property R.property⟩
  | t =>
    match h : scanLeaf table t with
    | some l => some ⟨.leaf l,.leaf ((leaf_exact table t l).mp h)⟩
    | none => none
termination_by structural t => t

def Leaf.lower (x : Leaf n) (v : Fin n → Ty) : Prop :=
  match x.arm with
  | .literal b => Subtype (.base b) (v x.refs.handler.center)
  | _ => True

def Leaf.minimum (x : Leaf n) (v : Fin n → Ty) (key : SymbolicCenter.Ref n → Nat) : Computation :=
  let A := v x.refs.request.center
  let B := v x.refs.handler.center
  let rq := key x.refs.request
  let hd := key x.refs.handler
  match x.arm with
  | .send => ShallowBoundary.mixedMinimum rq A B
  | .literal _ => LiteralResume.minimum rq A
  | .discard => DiscardContinuation.minimum rq hd A

def rawCondition (v : Fin n → Ty) : Plan n → Prop
  | .leaf l => l.lower v
  | .pair l r => rawCondition v l ∧ rawCondition v r

def obligations (v : Fin n → Ty) : Plan n → Prop
  | .leaf l => l.refs.Holds v ∧ l.lower v
  | .pair l r => obligations v l ∧ obligations v r

def value (v : Fin n → Ty) (key : SymbolicCenter.Ref n → Nat) : Plan n → Ty
  | .leaf l => (l.minimum v key).1
  | .pair l r => Common.pair (value v key l) (value v key r)

def minimum (v : Fin n → Ty) (key : SymbolicCenter.Ref n → Nat) (p : Plan n) : Computation :=
  C679.LetEta.pure (value v key p)

theorem all_keep_conditions (v : Fin n → Ty) (p : Plan n) :
    obligations v p → rawCondition v p := by
  induction p with
  | leaf l => exact And.right
  | pair l r ihL ihR => exact fun h => ⟨ihL h.1,ihR h.2⟩

theorem leaf_typing (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (l : Leaf n)
    (auth : l.verified table t) (v : Fin n → Ty) (key : SymbolicCenter.Ref n → Nat) (c : Computation) :
    Typing (FamilyBundle.semantics table v key) [] t.embed c ↔
    l.lower v ∧ Comp.le Common.model (l.minimum v key) c := by
  obtain ⟨form,rq,hd⟩ := auth
  have rHit : (FamilyBundle.semantics table v key)[l.refs.sites.request]? =
      some (FixedSend.sig (key l.refs.request) (v l.refs.request.center)) := by
    simp only [FamilyBundle.semantics,List.getElem?_map,rq,Option.map_some]
  have hHit : (FamilyBundle.semantics table v key)[l.refs.sites.handler]? =
      some (FixedSend.sig (key l.refs.handler) (v l.refs.handler.center)) := by
    simp only [FamilyBundle.semantics,List.getElem?_map,hd,Option.map_some]
  rw [form]
  cases a : l.arm with
  | send =>
    simp only [Leaf.source,a,Arm.author,Leaf.lower,Leaf.minimum,true_and]
    exact ShallowBoundary.lambda_exact _ _ _ _ _ _ _ rHit hHit _
  | literal b =>
    simp only [Leaf.source,a,Arm.author,Leaf.lower,Leaf.minimum]
    exact LiteralResume.lambda_exact _ _ _ _ _ _ _ rHit hHit b _
  | discard =>
    simp only [Leaf.source,a,Arm.author,Leaf.lower,Leaf.minimum,true_and]
    exact DiscardContinuation.lambda_exact _ _ _ _ _ _ _ rHit hHit _

theorem leaf_minimum (v : Fin n → Ty) (key : SymbolicCenter.Ref n → Nat) (l : Leaf n) :
    minimum v key (.leaf l) = l.minimum v key := by
  cases h : l.arm <;> simp only [minimum,value,Leaf.minimum,h] <;> rfl

theorem raw_typing (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (p : Plan n)
    (auth : Checked table t p) (v : Fin n → Ty) (key : SymbolicCenter.Ref n → Nat) (c : Computation) :
    Typing (FamilyBundle.semantics table v key) [] t.embed c ↔
      rawCondition v p ∧ Comp.le Common.model (minimum v key p) c := by
  induction auth generalizing c with
  | @leaf t l h =>
    simp only [rawCondition,leaf_minimum]
    exact leaf_typing _ _ _ h v key _
  | @pair l L r R _ _ ihL ihR =>
    constructor
    · intro typed
      cases typed with
      | pair left right above =>
        have hl := (ihL _).mp left
        have hr := (ihR _).mp right
        refine ⟨⟨hl.1,hr.1⟩,?_⟩
        exact ⟨Common.subtype_trans ((Common.common_pair_iff _ _ _ _).mpr ⟨hl.2.1,hr.2.1⟩) above.1,
          Common.rowEmpty_le _⟩
    · rintro ⟨⟨left,right⟩,more⟩
      refine .pair ((ihL _).mpr ⟨left,C679.LetEta.comp_refl _⟩)
        ((ihR _).mpr ⟨right,C679.LetEta.comp_refl _⟩) ?_
      exact ⟨more.1,fun _ h => h.elim False.elim False.elim⟩

end Yulang.I143.C689.FamilyObligations
