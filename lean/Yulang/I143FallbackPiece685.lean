import Yulang.I143UsedFallback685

namespace Yulang.I143.C685.FallbackPiece
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm)
open Yulang.I143.C684

variable {n : Nat} {α : Type}
def checks (i : Fin n) : TyTerm (α ⊕ Fin n) → Bool
  | .var (.inr j) => decide (j = i)
  | .bottom => true
  | .inter a b => checks i a || checks i b
  | .union a b => checks i a && checks i b
  | _ => false

theorem checks_sound (i : Fin n) (f : TyTerm (α ⊕ Fin n)) (h : checks i f = true)
    (e : α → Computation) (ls : Fin n → Ty) :
    Common.Subtype (f.eval Common.model (localEnv e ls)) (ls i) := by
  induction f with
  | var j =>
    cases j with
    | inl a => contradiction
    | inr j =>
      have eq : j = i := of_decide_eq_true h
      subst j
      exact Common.subtype_refl _
  | bottom => exact CommonEffectTypeNormalisation.bottom_subtype _
  | inter a b ia ib =>
    simp only [checks,Bool.or_eq_true] at h
    rcases h with hit | hit
    · exact Common.subtype_trans
        (((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).1) (ia hit)
    · exact Common.subtype_trans
        (((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).2) (ib hit)
  | union a b ia ib =>
    simp only [checks,Bool.and_eq_true] at h
    obtain ⟨left,right⟩ := h
    exact (Common.common_union_is_join _ _ _).mpr ⟨ia left,ib right⟩
  | _ => contradiction

theorem below_cell (s : OpenPiece.Source n α) (l : Nat) (f : TyTerm (α ⊕ Fin n))
    (i : Fin n) (eq : (s.normal.cells l).term = .var (.inr i)) (hit : checks i f = true)
    (e : α → Computation) (ls : Fin n → Ty) :
    Common.Subtype (f.eval Common.model (localEnv e ls)) (((s.normal.cells l).den e).value ls) := by
  rw [← (s.normal.cells l).interp e ls,eq]
  exact checks_sound i f hit e ls

def used (l : Nat) (s : OpenPiece.Source n α) (f : TyTerm (α ⊕ Fin n))
    (notM : l ∉ s.normal.mandatory) (inC : l ∈ s.normal.constrained)
    (below : ∀ e ls, Common.Subtype (f.eval Common.model (localEnv e ls))
      (((s.normal.cells l).den e).value ls)) :
    OpenPiece.Source n α where
  code := .recordDefault l s.code f
  normal := s.normal.push l (s.normal.cells l)
  view e ls := by
    let f' := f.eval Common.model (localEnv e ls)
    have base := Common.common_default_congr l (s.view e ls)
      ⟨Common.subtype_refl f',Common.subtype_refl f'⟩
    have kept := UsedFallback.exact_concrete s.normal.mandatory s.normal.constrained l
      (fun j => ((s.normal.cells j).den e).value ls) f' s.normal.sub notM inC (below e ls)
    exact Common.equivalent_trans base (Common.equivalent_trans kept
      (s.normal.pushed_value l (s.normal.cells l) e ls))

def fill (l : Nat) (s : OpenPiece.Source n α) (f : TyTerm (α ⊕ Fin n)) :
    Option {p : OpenPiece.Source n α // p.code = .recordDefault l s.code f} :=
  if absent : l ∉ s.normal.constrained then
    some ⟨OpenPiece.missing l s f absent,rfl⟩
  else if notM : l ∉ s.normal.mandatory then
    match eq : (s.normal.cells l).term with
    | .var (.inr i) =>
      if hit : checks i f = true then
        some ⟨used l s f notM (Classical.not_not.mp absent) (below_cell s l f i eq hit),rfl⟩
      else none
    | _ => none
  else none

def scan : (t : TyTerm (α ⊕ Fin n)) → Option {s : OpenPiece.Source n α // s.code = t}
  | .union a b => OpenParser.mixedJoin a b
  | .recordDefault l s f => do
    let s' ← scan s
    let t ← fill l s'.val f
    some ⟨t.val,by rw [t.property,s'.property]⟩
  | _ => none
termination_by structural t => t

def asWeak (t : TyTerm (α ⊕ Fin n)) : Option {p : UniversalPiece.Piece n α // p.term = t} :=
  (scan t).map fun x => ⟨x.val.asPiece,x.property⟩

end Yulang.I143.C685.FallbackPiece
