import Yulang.I143DualPiece684

namespace Yulang.I143.C684.DualPiece
open Yulang.I143.C683 UniversalPiece
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm)
variable {n : Nat} {α : Type}

def chosen (l : Nat) (s : Layout n α) (f : Piece n α) : TyTerm (α ⊕ Fin n) :=
  OptionalDefault.select .bottom (.union · ·) (s.keys false) (s.keys true) l (s.cells true l).term f.term

def choose (l : Nat) (s : Layout n α) (f : Piece n α) :
    Option {z : Piece n α // z.term = chosen l s f} :=
  if hm : l ∈ s.keys false then
    if hc : l ∈ s.keys true then some ⟨s.cells true l,by simp [chosen,OptionalDefault.select,hm,hc]⟩
    else some ⟨fromTag (SpinePiece.reuse (.basic (.fixed .bottom))),by
      simp [chosen,OptionalDefault.select,hm,hc]; rfl⟩
  else
    if hc : l ∈ s.keys true then do
      let z ← endpoint (.union (s.cells true l).term f.term)
      some ⟨z.val,by simpa [chosen,OptionalDefault.select,hm,hc] using z.property⟩
    else some ⟨f,by simp [chosen,OptionalDefault.select,hm,hc]⟩

theorem chosen_interp (l : Nat) (s : Layout n α) (f : Piece n α) (e : α → Computation) (ls : Fin n → Ty) :
    (chosen l s f).eval Common.model (localEnv e ls) =
      OptionalDefault.selectTy (s.keys false) (s.keys true) l (s.values e ls true l) ((f.den e).value ls) := by
  by_cases hm : l ∈ s.keys false <;> by_cases hc : l ∈ s.keys true <;>
    simp [chosen,OptionalDefault.selectTy,OptionalDefault.select,hm,hc,TyTerm.eval,Piece.interp,Layout.values] <;> rfl

def fill (l : Nat) (s : Source n α) (f : Piece n α)
    (z : Piece n α) (proof : z.term = chosen l s.normal f) : Source n α where
  code := .recordDefault l s.code f.term
  normal := s.normal.push l z
  view e ls := by
    have base := Common.common_default_congr l (s.view e ls)
        ⟨Common.subtype_refl ((f.den e).value ls),Common.subtype_refl ((f.den e).value ls)⟩
    have target := DualDefault.concrete_exact (s.normal.keys false) (s.normal.keys true) l
      (s.normal.values e ls) ((f.den e).value ls) (s.normal.coherent e ls)
    have tail := s.normal.push_view l z e ls
    have eq : ((z.den e).value ls) =
        OptionalDefault.selectTy (s.normal.keys false) (s.normal.keys true) l
          (s.normal.values e ls true l) ((f.den e).value ls) := by
      rw [← z.interp,proof,chosen_interp]
    rw [eq] at tail
    change Common.Equivalent (Common.recordDefault l (s.code.eval Common.model (localEnv e ls))
      (f.term.eval Common.model (localEnv e ls))) _
    rw [f.interp]
    exact Common.equivalent_trans base (Common.equivalent_trans target tail)

def update (l : Nat) (s : Source n α) (f : Piece n α) :
    Option {p : Source n α // p.code = .recordDefault l s.code f.term} := do
  let z ← choose l s.normal f
  some ⟨fill l s f z.val z.property,rfl⟩

def pushExplicit (l : Nat) (p : Piece n α) (s : Source n α) : Source n α where
  code := .record l p.term s.code
  normal := s.normal.push l p
  view e ls := by
    have eq := s.view e ls
    change Common.Equivalent (Common.record l (p.term.eval Common.model (localEnv e ls))
      (s.code.eval Common.model (localEnv e ls))) _
    rw [p.interp]
    exact Common.equivalent_trans
      ⟨Common.common_record_mono l (Common.subtype_refl _) eq.1,
        Common.common_record_mono l (Common.subtype_refl _) eq.2⟩
      (s.normal.push_view l p e ls)

end Yulang.I143.C684.DualPiece
