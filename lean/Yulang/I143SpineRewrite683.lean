import Yulang.I143SpinePiece683

/-! Model-equivalent factoring for reconstructed raw spines.
The same clause certificate is used after the pass. -/
namespace Yulang.I143.C683.SpineRewrite

open Common (Ty Subtype)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open Yulang.I143.C682
open SpinePiece (Piece)
open Yulang.I143.C680
open Yulang.I143.C679
open Yulang.I143.C678.ScopedLower (conj conj_exact)
open C680.AxesUpper (View erasePreferred erasePreferred_exact)

variable {scopes n : Nat} {α β : Type}

inductive Atom (n : Nat) (α : Type) where
  | left : Piece n α → TyTerm α → Atom n α
  | right : TyTerm α → Piece n α → Atom n α

def Atom.sides : Atom n α → TyTerm (α ⊕ Fin n) × TyTerm (α ⊕ Fin n)
  | .left p upper => (p.term,upper.rename Sum.inl)
  | .right lower p => (lower.rename Sum.inl,p.term)

def Atom.reduced : Atom n α → Formula scopes α
  | .left p upper => .core (.tyLe (p.pol true) upper)
  | .right lower p => .core (.tyLe lower (p.pol false))

def Atom.original (c : Atom n α) : Formula scopes α :=
  .forallTypes n (.core (.tyLe c.sides.1 c.sides.2))

theorem Atom.exact (c : Atom n α) (e : α → Computation) :
    (c.reduced (scopes := scopes)).Holds e ↔ (c.original (scopes := scopes)).Holds e := by
  cases c with
  | left p upper =>
    simp only [Atom.reduced,Atom.original,Atom.sides,Formula.Holds,Core.PresenceGeneration.Formula.Holds,
      Piece.hi,Piece.interp,TyTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
    exact ((p.den e).isLeastUpper _).symm
  | right lower p =>
    simp only [Atom.reduced,Atom.original,Atom.sides,Formula.Holds,Core.PresenceGeneration.Formula.Holds,
      Piece.low,Piece.interp,TyTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
    exact ((p.den e).isGreatestLower _).symm

abbrev Decoder := {n : Nat} → {α : Type} →
  (t : TyTerm (α ⊕ Fin n)) → Option {p : Piece n α // p.term = t}

variable (decode : Decoder)

private def detectLeft (l r : TyTerm (α ⊕ Fin n)) : Option {c : Atom n α // (l,r) = c.sides} :=
  match hr : CaptureRestore.ty r with
  | none => none
  | some ru => do
    let pl ← decode l
    if pl.val.learned then
      some ⟨.left pl.val ru,by simp only [Atom.sides,pl.property,CaptureRestore.ty_exact r ru hr]⟩
    else none

private def detectRight (l r : TyTerm (α ⊕ Fin n)) : Option {c : Atom n α // (l,r) = c.sides} :=
  match hl : CaptureRestore.ty l with
  | none => none
  | some lu => do
    let pr ← decode r
    if pr.val.learned then
      some ⟨.right lu pr.val,by simp only [Atom.sides,pr.property,CaptureRestore.ty_exact l lu hl]⟩
    else none

def detect (l r : TyTerm (α ⊕ Fin n)) : Option (Atom n α) :=
  ((detectLeft decode l r).orElse fun _ => detectRight decode l r).map _root_.Subtype.val

theorem detect_exact (l r : TyTerm (α ⊕ Fin n)) (c : Atom n α)
    (found : detect decode l r = some c) : (l,r) = c.sides := by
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
      (CapturedBounds.lower v r).bind fun r' => detect decode l' r'
  | _ => none

theorem extract_exact [DecidableEq α] (v : View n β α) (f : Formula scopes β) (c : Atom n α)
    (checked : extract decode v f = some c) (e : α → Computation) (ls : Fin n → Ty)
    (actual : β → Computation) (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ holds c e ls := by
  unfold extract at checked
  split at checked
  next l r =>
    simp only [Option.bind_eq_some_iff] at checked
    obtain ⟨l',hl,r',hr,done⟩ := checked
    have rebuilt := detect_exact decode _ _ _ done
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
  match extract decode v f with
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
  | _, v, f => leaf decode v f

def All (tests : List (Atom n α)) (e : α → Computation) (ls : Fin n → Common.Ty) : Prop :=
  ∀ t ∈ tests, holds t e ls

theorem leaf_exact [DecidableEq α] (v : View n β α) (f : Formula scopes β)
    (e : α → Computation) (ls : Fin n → Common.Ty) (actual : β → Computation)
    (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ All (leaf decode v f).tests e ls ∧ (leaf decode v f).residual.Holds actual := by
  unfold leaf
  split
  next c h =>
    simpa [All,Formula.Holds,Core.PresenceGeneration.Formula.Holds] using
      extract_exact decode _ _ _ h _ _ _ agrees
  next => simp [All]

theorem factor_exact [DecidableEq α] (f : Formula scopes β) (v : View n β α)
    (e : α → Computation) (ls : Fin n → Common.Ty) (actual : β → Computation)
    (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ All (factor decode v f).tests e ls ∧ (factor decode v f).residual.Holds actual := by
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
  | core | rowLe | or | forallTypes => exact leaf_exact decode _ _ _ _ _ agrees

def compact [DecidableEq α] (f : Formula scopes (α ⊕ Fin n)) : Formula scopes α :=
  let p := factor decode some f
  .and (conj (p.tests.map Atom.reduced)) (erasePreferred p.residual)

theorem compact_exact [DecidableEq α] (f : Formula scopes (α ⊕ Fin n)) (e : α → Computation) :
    (compact decode f).Holds e ↔ (Formula.forallTypes n f).Holds e := by
  let p := factor decode some f
  change (conj (p.tests.map Atom.reduced)).Holds e ∧
    (erasePreferred p.residual).Holds e ↔ ∀ ls : Fin n → Common.Ty, f.Holds (localEnv e ls)
  rw [conj_exact,erasePreferred_exact]
  have hf (ls : Fin n → Common.Ty) :
      f.Holds (localEnv e ls) ↔ All p.tests e ls ∧ p.residual.Holds (localEnv e ls) := by
    exact factor_exact decode _ _ _ _ _ (fun x y eq => congrArg (localEnv e ls) (Option.some.inj eq))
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
  | _, _, .forallTypes _ a => compact decode (pass a)

theorem pass_exact : {β : Type} → (d : DecidableEq β) → (f : Formula scopes β) →
    (e : β → Computation) → (@pass scopes decode β d f).Holds e ↔ f.Holds e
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
    exact (compact_exact decode (pass decode a) e).trans (forall_congr' fun _ => pass_exact inferInstance a _)


end Yulang.I143.C683.SpineRewrite
