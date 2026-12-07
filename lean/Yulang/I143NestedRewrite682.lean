import Yulang.I143NestedEnvelope682
import Yulang.I143CaptureRestore682

/-! Eliminate a one-sided universal subtyping test over an actual
captured arrow term. Both endpoints sharing a variable remains a
separate, unsupported case. The parser supplies no solver results. -/
namespace Yulang.I143.C682.NestedRewrite

open Common (Ty Subtype)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open Yulang.I143.C680
open Yulang.I143.C679
open Yulang.I143.C678.ScopedLower (conj conj_exact)
open C680.AxesUpper (View erasePreferred erasePreferred_exact)

variable {scopes n : Nat} {α β : Type}

inductive Shape (n : Nat) (α : Type) where
  | hole : Fin n → Shape n α
  | fixed : TyTerm α → Shape n α
  | pair : Shape n α → Shape n α → Shape n α
  | variant : Nat → Shape n α → Shape n α
  | required : Bool → Nat → Shape n α → Shape n α
  | fn : Shape n α → RowTerm α → Shape n α → RowTerm α → Shape n α

def Shape.encode : Shape n α → TyTerm (α ⊕ Fin n)
  | .hole i => .var (.inr i)
  | .fixed t => t.rename Sum.inl
  | .pair a b => .pair a.encode b.encode
  | .variant l a => .variant l a.encode
  | .required raw l a => if raw then .record l a.encode .emptyRecord else .required l a.encode
  | .fn a ri b ro => .arrow a.encode (ri.rename Sum.inl) b.encode (ro.rename Sum.inl)

def Shape.extreme (polarity : Bool) : Shape n α → TyTerm α
  | .hole _ => if polarity then .top else .bottom
  | .fixed t => t
  | .pair a b => .pair (a.extreme polarity) (b.extreme polarity)
  | .variant l a => .variant l (a.extreme polarity)
  | .required _ l a => .required l (a.extreme polarity)
  | .fn a ri b ro => .arrow (a.extreme (!polarity)) ri (b.extreme polarity) ro

def Shape.denote (e : α → Computation) : Shape n α → NestedEnvelope.Template (Fin n)
  | .hole i => .hole i
  | .fixed t => .fixed (t.eval Common.model e)
  | .pair a b => .pair (a.denote e) (b.denote e)
  | .variant l a => .variant l (a.denote e)
  | .required _ l a => .required l (a.denote e)
  | .fn a ri b ro => .fn (a.denote e) (ri.eval Common.model e) (b.denote e) (ro.eval Common.model e)

theorem Shape.encode_exact (s : Shape n α) (e : α → Computation) (ls : Fin n → Ty) :
    s.encode.eval Common.model (localEnv e ls) = NestedEnvelope.eval ls (s.denote e) := by
  induction s with
  | hole i => rfl
  | fixed t =>
    simp only [Shape.encode,Shape.denote,NestedEnvelope.eval,TyTerm.eval_rename,
      CommonEffectRequestGeneration.localEnv_comp_inl]
  | pair a b ha hb =>
    simp only [Shape.encode,Shape.denote,NestedEnvelope.eval,TyTerm.eval,ha,hb]
    rfl
  | variant l a ha =>
    simp only [Shape.encode,Shape.denote,NestedEnvelope.eval,TyTerm.eval,ha]
    rfl
  | required raw l a ha =>
    cases raw <;>
      simp only [Shape.encode,Shape.denote,NestedEnvelope.eval,TyTerm.eval,ha,Bool.false_eq_true,↓reduceIte]
    all_goals rfl
  | fn a ri b ro ha hb =>
    simp only [Shape.encode,Shape.denote,NestedEnvelope.eval,TyTerm.eval,ha,hb,
      RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
    rfl

theorem Shape.extreme_exact (s : Shape n α) (e : α → Computation) (polarity : Bool) :
    (s.extreme polarity).eval Common.model e = NestedEnvelope.extreme polarity (s.denote e) := by
  induction s generalizing polarity with
  | hole i => cases polarity <;> rfl
  | fixed t => rfl
  | pair a b ha hb =>
    simp only [Shape.extreme,Shape.denote,NestedEnvelope.extreme,TyTerm.eval,ha,hb]
    rfl
  | variant l a ha =>
    simp only [Shape.extreme,Shape.denote,NestedEnvelope.extreme,TyTerm.eval,ha]
    rfl
  | required raw l a ha =>
    simp only [Shape.extreme,Shape.denote,NestedEnvelope.extreme,TyTerm.eval,ha]
    rfl
  | fn a ri b ro ha hb =>
    simp only [Shape.extreme,Shape.denote,NestedEnvelope.extreme,TyTerm.eval,ha,hb]
    rfl

def Shape.hasHole : Shape n α → Bool
  | .hole _ => true
  | .fixed _ => false
  | .pair a b => a.hasHole || b.hasHole
  | .variant _ a => a.hasHole
  | .required _ _ a => a.hasHole
  | .fn a _ b _ => a.hasHole || b.hasHole

private def Shape.closed (t : TyTerm (α ⊕ Fin n)) : Option {p : Shape n α // p.encode = t} :=
  match h : CaptureRestore.ty t with
  | none => none
  | some p => some ⟨.fixed p,CaptureRestore.ty_exact t p h⟩

def Shape.parse : (t : TyTerm (α ⊕ Fin n)) → Option {p : Shape n α // p.encode = t}
  | .var (.inr i) => some ⟨.hole i,rfl⟩
  | .pair a b => do
    let x ← parse a
    let y ← parse b
    some ⟨.pair x.val y.val,by simp only [encode,x.property,y.property]⟩
  | .variant l a => do
    let x ← parse a
    some ⟨.variant l x.val,by simp only [encode,x.property]⟩
  | .required l a => do
    let x ← parse a
    some ⟨.required false l x.val,by simp only [encode,Bool.false_eq_true,↓reduceIte,x.property]⟩
  | .record l a .emptyRecord => do
    let x ← parse a
    some ⟨.required true l x.val,by simp only [encode,↓reduceIte,x.property]⟩
  | .arrow a ri b ro => do
    let x ← parse a
    let y ← parse b
    match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
    | some si, some so =>
      some ⟨.fn x.val si y.val so,by
        simp only [encode,x.property,y.property,CaptureRestore.row_exact ri si hi,CaptureRestore.row_exact ro so ho]⟩
    | _,_ => none
  | t => closed t

inductive Atom (n : Nat) (α : Type) where
  | left : Shape n α → TyTerm α → Atom n α
  | right : TyTerm α → Shape n α → Atom n α

def Atom.sides : Atom n α → TyTerm (α ⊕ Fin n) × TyTerm (α ⊕ Fin n)
  | .left p upper => (p.encode,upper.rename Sum.inl)
  | .right lower p => (lower.rename Sum.inl,p.encode)

def Atom.reduced : Atom n α → Formula scopes α
  | .left p upper => .core (.tyLe (p.extreme true) upper)
  | .right lower p => .core (.tyLe lower (p.extreme false))

def Atom.original (c : Atom n α) : Formula scopes α :=
  .forallTypes n (.core (.tyLe c.sides.1 c.sides.2))

theorem Atom.exact (c : Atom n α) (e : α → Computation) :
    (c.reduced (scopes := scopes)).Holds e ↔ (c.original (scopes := scopes)).Holds e := by
  cases c with
  | left p upper =>
    simp only [Atom.reduced,Atom.original,Atom.sides,Formula.Holds,Core.PresenceGeneration.Formula.Holds,
      Shape.extreme_exact,Shape.encode_exact,TyTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
    exact (NestedEnvelope.concrete_upper _ _).symm
  | right lower p =>
    simp only [Atom.reduced,Atom.original,Atom.sides,Formula.Holds,Core.PresenceGeneration.Formula.Holds,
      Shape.extreme_exact,Shape.encode_exact,TyTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
    exact (NestedEnvelope.concrete_lower _ _).symm

private def detectLeft (l r : TyTerm (α ⊕ Fin n)) : Option {c : Atom n α // (l,r) = c.sides} :=
  match hr : CaptureRestore.ty r with
  | none => none
  | some ru => do
    let pl ← Shape.parse l
    if pl.val.hasHole then
      some ⟨.left pl.val ru,by simp only [Atom.sides,pl.property,CaptureRestore.ty_exact r ru hr]⟩
    else none

private def detectRight (l r : TyTerm (α ⊕ Fin n)) : Option {c : Atom n α // (l,r) = c.sides} :=
  match hl : CaptureRestore.ty l with
  | none => none
  | some lu => do
    let pr ← Shape.parse r
    if pr.val.hasHole then
      some ⟨.right lu pr.val,by simp only [Atom.sides,pr.property,CaptureRestore.ty_exact l lu hl]⟩
    else none

def detect (l r : TyTerm (α ⊕ Fin n)) : Option (Atom n α) :=
  ((detectLeft l r).orElse fun _ => detectRight l r).map _root_.Subtype.val

theorem detect_exact (l r : TyTerm (α ⊕ Fin n)) (c : Atom n α)
    (found : detect l r = some c) : (l,r) = c.sides := by
  obtain ⟨d,h,rfl⟩ := Option.map_eq_some_iff.mp found
  exact d.property

def holds (c : Atom n α) (e : α → Computation) (ls : Fin n → Common.Ty) : Prop :=
  Common.Subtype (c.sides.1.eval Common.model (localEnv e ls))
    (c.sides.2.eval Common.model (localEnv e ls))

theorem atom_bridge (c : Atom n α) (e : α → Computation) :
    (c.reduced (scopes := scopes)).Holds e ↔ ∀ ls, holds c e ls :=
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


end Yulang.I143.C682.NestedRewrite
