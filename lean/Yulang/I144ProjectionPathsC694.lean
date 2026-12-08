import Yulang.I144EnvelopeSearchC694

namespace Yulang.I144.C694.ProjectionPath
open Core.PresenceGeneration (TyTerm Comp)
open CommonEffectRecursiveSource (Expr Binding Typing SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I141.C675 (Resolved)

inductive Side where
  | left | right
  deriving DecidableEq

abbrev Path := List Side

def step (side : Side) (e : Resolved s) : Resolved s :=
  match side with | .left => .fst e | .right => .snd e

def follow (p : Path) (e : Resolved s) : Resolved s :=
  match p with | [] => e | d::tail => follow tail (step d e)

theorem follow_append (p q : Path) (e : Resolved s) :
    follow (p++q) e = follow q (follow p e) := by
  induction p generalizing e with
  | nil => rfl
  | cons d p ih => exact ih (step d e)

def Rooted (k : Nat) (e : Resolved s) :=
  {p : Path // follow p (.var k) = e}

def see (k : Nat) (e : Resolved s) : Option (Rooted k e) :=
  match e with
  | .var j => if h : k = j then some ⟨[],h ▸ rfl⟩ else none
  | .fst a => (see k a).map fun p =>
    ⟨p.val ++ [.left],by rw [follow_append,p.property]; rfl⟩
  | .snd a => (see k a).map fun p =>
    ⟨p.val ++ [.right],by rw [follow_append,p.property]; rfl⟩
  | _ => none

inductive Walk : Path → TyTerm α → TyTerm α → Type where
  | stay (a : TyTerm α) : Walk [] a a
  | left (b : TyTerm α) : Walk p a z → Walk (.left :: p) (.pair a b) z
  | right (a : TyTerm α) : Walk p b z → Walk (.right :: p) (.pair a b) z

def get (p : Path) (t : TyTerm α) : Option (Σ a : TyTerm α, Walk p t a) :=
  match p,t with
  | [],t => some ⟨t,.stay t⟩
  | .left :: p,.pair a b => (get p a).map fun x => ⟨x.1,.left b x.2⟩
  | .right :: p,.pair a b => (get p b).map fun x => ⟨x.1,.right a x.2⟩
  | _,_ => none

def Least (S : List SemanticSignature) (Γ : List (Binding s)) (e : Expr s)
    (minimum : Computation) : Prop :=
  ∀ out, Typing S Γ e out ↔ Comp.le Common.model minimum out

theorem min_fst {S : List SemanticSignature} {Γ : List (Binding s)} {e : Expr s}
    (a b : Common.Ty) (least : Least S Γ e (pure (Common.model.pair a b))) :
    Least S Γ (.fst e) (pure a) := by
  intro out
  constructor
  · intro h
    obtain ⟨x,y,row,body,le⟩ := (Typing.fst_iff _ _ _ _).mp h
    have lr := (least _).mp body
    have l := ((Common.common_pair_iff _ _ _ _).mp lr.1).1
    exact le_trans _ (x,row) _ ⟨l,lr.2⟩ le
  · intro le
    have body := (least (pure (Common.model.pair a b))).mpr (comp_refl _)
    exact .fst body le

theorem min_snd {S : List SemanticSignature} {Γ : List (Binding s)} {e : Expr s}
    (a b : Common.Ty) (least : Least S Γ e (pure (Common.model.pair a b))) :
    Least S Γ (.snd e) (pure b) := by
  intro out
  constructor
  · intro h
    obtain ⟨x,y,row,body,le⟩ := (Typing.snd_iff _ _ _ _).mp h
    have lr := (least _).mp body
    have r := ((Common.common_pair_iff _ _ _ _).mp lr.1).2
    exact le_trans _ (y,row) _ ⟨r,lr.2⟩ le
  · intro le
    have body := (least (pure (Common.model.pair a b))).mpr (comp_refl _)
    exact .snd body le

theorem Walk.least {p : Path} {t u : TyTerm α} (w : Walk p t u)
    (val : α → Computation) (S : List SemanticSignature) (Γ : List (Binding s))
    (source : Resolved s) (l : Least S Γ source.embed (pure (t.eval Common.model val))) :
    Least S Γ (follow p source).embed (pure (u.eval Common.model val)) := by
  induction w generalizing source with
  | stay a => exact l
  | left b w ih =>
    exact ih (.fst source) (min_fst _ _ l)
  | right a w ih =>
    exact ih (.snd source) (min_snd _ _ l)

theorem rooted_least {k : Nat} {t u : TyTerm α} {e : Resolved s}
    (q : Rooted k e) (w : Walk q.val t u) (val : α → Computation)
    (S : List SemanticSignature) (Γ : List (Binding s))
    (slot : Γ[k]? = some (.mono (pure (t.eval Common.model val)))) :
    Least S Γ e.embed (pure (u.eval Common.model val)) := by
  have base : Least S Γ (Resolved.var (scopes := s) k).embed
      (pure (t.eval Common.model val)) := fun _ => Yulang.I143.C679.PurePairLet.mono_var slot
  have out := w.least val S Γ (.var k) base
  rwa [q.property] at out

end Yulang.I144.C694.ProjectionPath
