import Yulang.I143FullySharedEnvelope681

/-! Compile only a captured complete all-shared atom. The rebuilt
endpoints have the very same binder in all three positions. -/
namespace Yulang.I143.C681.FullySharedRewrite

open Common (Ty Subtype)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open Yulang.I143.C680
open Yulang.I143.C679
open Yulang.I143.C678.ScopedLower (conj conj_exact)
open C680.AxesUpper (View erasePreferred erasePreferred_exact)

variable {scopes n : Nat} {α β : Type}

structure Atom (n : Nat) (α : Type) where
  binder : Fin n
  incoming : RowTerm α
  outgoing : RowTerm α
  result : TyTerm α
  upper : TyTerm α

def Atom.sides (x : Atom n α) : TyTerm (α ⊕ Fin n) × TyTerm (α ⊕ Fin n) :=
  let a : TyTerm (α ⊕ Fin n) := .var (.inr x.binder)
  let b := TyTerm.arrow (TyTerm.arrow a .empty a .empty) .empty a .empty
  (.arrow b (x.incoming.rename Sum.inl) (x.result.rename Sum.inl) (x.outgoing.rename Sum.inl),
    x.upper.rename Sum.inl)

def Atom.reduced (x : Atom n α) : Formula s α :=
  let d := TyTerm.arrow (.arrow .bottom .empty .top .empty) .empty .bottom .empty
  .core (.tyLe (.arrow d x.incoming x.result x.outgoing) x.upper)

def Atom.original (x : Atom n α) : Formula s α :=
  .forallTypes n (.core (.tyLe x.sides.1 x.sides.2))

theorem Atom.exact (x : Atom n α) (e : α → Computation) :
    (x.reduced (s := s)).Holds e ↔ (x.original (s := s)).Holds e := by
  unfold Atom.reduced Atom.original Atom.sides
  simp only [Formula.Holds,Core.PresenceGeneration.Formula.Holds,TyTerm.eval,TyTerm.eval_rename,
    RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
  refine (FullySharedEnvelope.least _ _ _ _).symm.trans ?_
  exact ⟨fun all ls => all (ls x.binder),fun all a => all (fun _ => a)⟩

def detect [DecidableEq α] (l r : TyTerm (α ⊕ Fin n)) : Option (Atom n α) :=
  match l with
  | .arrow (.arrow (.arrow (.var (.inr i)) .empty (.var (.inr _)) .empty)
      .empty (.var (.inr _)) .empty) incoming result outgoing =>
    let data : Atom n α := ⟨i,incoming.subst AxesUpper.drop,outgoing.subst AxesUpper.drop,
      result.subst AxesUpper.drop,r.subst AxesUpper.drop⟩
    if (l,r) = data.sides then some data else none
  | _ => none

theorem detect_exact [DecidableEq α] (l r : TyTerm (α ⊕ Fin n)) (x : Atom n α) (found : detect l r = some x) :
    (l,r) = x.sides := by
  unfold detect at found
  split at found
  next i j k ri t ro =>
    dsimp only at found
    split at found
    next eq =>
      cases found
      exact eq
    next => contradiction
  next => contradiction


def holds (c : Atom n α) (e : α → Computation) (ls : Fin n → Common.Ty) : Prop :=
  Common.Subtype (c.sides.1.eval Common.model (localEnv e ls))
    (c.sides.2.eval Common.model (localEnv e ls))

theorem atom_bridge (c : Atom n α) (e : α → Computation) :
    (c.reduced (s := scopes)).Holds e ↔ ∀ ls, holds c e ls :=
  c.exact e

def extract [DecidableEq α] (v : View n β α) : Formula scopes β → Option (Atom n α)
  | .core (.tyLe l r) =>
    (CapturedBounds.lower v l).bind fun l' =>
      (CapturedBounds.lower v r).bind fun r' => detect l' r'
  | _ => none

theorem extract_exact [DecidableEq α] (v : View n β α) (f : Formula scopes β) (c : Atom n α)
    (checked : extract v f = some c) (e : α → Computation) (ls : Fin n → Ty)
    (actual : β → Computation) (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ holds c e ls := by
  unfold extract at checked
  split at checked
  next l r =>
    simp only [Option.bind_eq_some_iff] at checked
    obtain ⟨l',hl,r',hr,done⟩ := checked
    have rebuilt := detect_exact _ _ _ done
    have el := congrArg Prod.fst rebuilt
    have er := congrArg Prod.snd rebuilt
    change l' = c.sides.1 at el
    change r' = c.sides.2 at er
    subst l'
    subst r'
    change Subtype (l.eval Common.model actual) (r.eval Common.model actual) ↔ _
    rw [← CapturedBounds.lower_exact _ _ _ agrees _ _ hl,
      ← CapturedBounds.lower_exact _ _ _ agrees _ _ hr]
    rfl
  next => contradiction

structure Parts (scopes n : Nat) (β α : Type) where
  tests : List (Atom n α)
  residual : Formula scopes β

def leaf [DecidableEq α] (v : View n β α) (f : Formula scopes β) : Parts scopes n β α :=
  match extract v f with
  | some test => ⟨[test],.core .top⟩
  | none => ⟨[],f⟩

def factor [DecidableEq α] : {β : Type} → View n β α → Formula scopes β → Parts scopes n β α
  | _, v, .and a b =>
    let p := factor v a
    let q := factor v b
    ⟨p.tests ++ q.tests,.and p.residual q.residual⟩
  | _, v, .existsSlot a =>
    let p := factor (CapturedBounds.slot v) a
    ⟨p.tests,.existsSlot p.residual⟩
  | _, v, .existsTypes n a =>
    let p := factor (CapturedBounds.tel v) a
    ⟨p.tests,.existsTypes n p.residual⟩
  | _, v, f => leaf v f

def All (tests : List (Atom n α)) (e : α → Computation) (ls : Fin n → Common.Ty) : Prop :=
  ∀ t ∈ tests, holds t e ls

theorem leaf_exact [DecidableEq α] (v : View n β α) (f : Formula scopes β)
    (e : α → Computation) (ls : Fin n → Common.Ty) (actual : β → Computation)
    (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ All (leaf v f).tests e ls ∧ (leaf v f).residual.Holds actual := by
  unfold leaf
  split
  next c h =>
    simpa [All,Formula.Holds,Core.PresenceGeneration.Formula.Holds] using
      extract_exact _ _ _ h _ _ _ agrees
  next => simp [All]

theorem factor_exact [DecidableEq α] (f : Formula scopes β) (v : View n β α)
    (e : α → Computation) (ls : Fin n → Common.Ty) (actual : β → Computation)
    (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ All (factor v f).tests e ls ∧ (factor v f).residual.Holds actual := by
  induction f with
  | and a b ha hb =>
    simp only [factor,Formula.Holds,All,List.mem_append,or_imp,forall_and]
    exact (and_congr (ha v actual agrees) (hb v actual agrees)).trans and_and_and_comm
  | existsSlot a ha =>
    simp only [factor,Formula.Holds]
    exact (exists_congr (fun w => ha _ _ (CapturedBounds.slot_agrees _ _ _ agrees w))).trans
      ⟨fun ⟨w,v,r⟩ => ⟨v,w,r⟩,fun ⟨v,w,r⟩ => ⟨w,v,r⟩⟩
  | existsTypes n a ha =>
    simp only [factor,Formula.Holds]
    exact (exists_congr (fun w => ha _ _ (CapturedBounds.tel_agrees _ _ _ agrees w))).trans
      ⟨fun ⟨w,v,r⟩ => ⟨v,w,r⟩,fun ⟨v,w,r⟩ => ⟨w,v,r⟩⟩
  | core | rowLe | or | forallTypes => exact leaf_exact _ _ _ _ _ agrees

def compact [DecidableEq α] (f : Formula scopes (α ⊕ Fin n)) : Formula scopes α :=
  let p := factor some f
  .and (conj (p.tests.map Atom.reduced)) (erasePreferred p.residual)

theorem compact_exact [DecidableEq α] (f : Formula scopes (α ⊕ Fin n)) (e : α → Computation) :
    (compact f).Holds e ↔ (Formula.forallTypes n f).Holds e := by
  let p := factor some f
  change (conj (p.tests.map Atom.reduced)).Holds e ∧
    (erasePreferred p.residual).Holds e ↔ ∀ ls : Fin n → Common.Ty, f.Holds (localEnv e ls)
  rw [conj_exact,erasePreferred_exact]
  have hf (ls : Fin n → Common.Ty) :
      f.Holds (localEnv e ls) ↔ All p.tests e ls ∧ p.residual.Holds (localEnv e ls) := by
    exact factor_exact _ _ _ _ _ (fun x y eq => congrArg (localEnv e ls) (Option.some.inj eq))
  constructor
  · rintro ⟨tests,rem⟩ ls
    refine (hf ls).mpr ⟨?_,rem ls⟩
    intro t h
    exact (atom_bridge t e).mp (tests t.reduced (List.mem_map.mpr ⟨t,h,rfl⟩)) ls
  · intro all
    refine ⟨?_,fun ls => ((hf ls).mp (all ls)).2⟩
    intro g found
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp found
    exact (atom_bridge t e).mpr (fun ls => ((hf ls).mp (all ls)).1 t h)

def pass : {β : Type} → [DecidableEq β] → Formula scopes β → Formula scopes β
  | _, _, .core a => .core a
  | _, _, .rowLe a b => .rowLe a b
  | _, _, .and a b => .and (pass a) (pass b)
  | _, _, .or a b => .or (pass a) (pass b)
  | _, _, .existsSlot a => .existsSlot (pass a)
  | _, _, .existsTypes n a => .existsTypes n (pass a)
  | _, _, .forallTypes _ a => compact (pass a)

theorem pass_exact : {β : Type} → (d : DecidableEq β) → (f : Formula scopes β) →
    (e : β → Computation) → (@pass scopes β d f).Holds e ↔ f.Holds e
  | _, _, .core _, _ | _, _, .rowLe .., _ => Iff.rfl
  | _, d, .and a b, e => and_congr (pass_exact d a e) (pass_exact d b e)
  | _, d, .or a b, e => or_congr (pass_exact d a e) (pass_exact d b e)
  | _, d, .existsSlot a, e => by
    letI := d
    exact exists_congr (fun _ => pass_exact inferInstance a _)
  | _, d, .existsTypes _ a, e => by
    letI := d
    exact exists_congr (fun _ => pass_exact inferInstance a _)
  | _, d, .forallTypes n a, e => by
    letI := d
    exact (compact_exact (pass a) e).trans (forall_congr' fun _ => pass_exact inferInstance a _)


end Yulang.I143.C681.FullySharedRewrite
