import Yulang.I143DualResume684

/-! Preserve an unparsed fallback only after proving that the target field
is mandatory. The exact Common observation law decides its irrelevance. -/
namespace Yulang.I143.C684.LazyDefault
open C683 UniversalPiece DualPiece
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm)
variable {n : Nat} {α : Type}

def kept (s : Layout n α) (l : Nat) : Piece n α :=
  if l ∈ s.keys true then s.cells true l
  else fromTag (SpinePiece.reuse (.basic (.fixed .bottom)))

theorem kept_value (s : Layout n α) (l : Nat) (existing : l ∈ s.keys false)
    (fallback : Ty) (e : α → Computation) (ls : Fin n → Ty) :
    ((kept s l).den e).value ls =
      OptionalDefault.selectTy (s.keys false) (s.keys true) l (s.values e ls true l) fallback := by
  by_cases present : l ∈ s.keys true <;>
    simp [kept,OptionalDefault.selectTy,OptionalDefault.select,existing,present,Layout.values] <;> rfl

theorem fallback_unused (s : Layout n α) (l : Nat) (existing : l ∈ s.keys false)
    (f g : Ty) (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent (Common.recordDefault l ((s.env e).value ls) f)
      (Common.recordDefault l ((s.env e).value ls) g) := by
  have hf := DualDefault.concrete_exact (s.keys false) (s.keys true) l (s.values e ls) f (s.coherent e ls)
  have hg := DualDefault.concrete_exact (s.keys false) (s.keys true) l (s.values e ls) g (s.coherent e ls)
  rw [← kept_value _ _ existing f e ls] at hf
  rw [← kept_value _ _ existing g e ls] at hg
  exact Common.equivalent_trans hf ⟨hg.2,hg.1⟩

def retain (s : Source n α) (l : Nat) (f : TyTerm (α ⊕ Fin n)) (existing : l ∈ s.normal.keys false) :
    Source n α where
  code := .recordDefault l s.code f
  normal := s.normal.push l (kept s.normal l)
  view e ls := by
    let f' := f.eval Common.model (localEnv e ls)
    have base := Common.common_default_congr l (s.view e ls) ⟨Common.subtype_refl f',Common.subtype_refl f'⟩
    have next := DualDefault.concrete_exact (s.normal.keys false) (s.normal.keys true) l
      (s.normal.values e ls) f' (s.normal.coherent e ls)
    rw [← kept_value _ _ existing f' e ls] at next
    exact Common.equivalent_trans base (Common.equivalent_trans next
      (s.normal.push_view l (kept s.normal l) e ls))

end Yulang.I143.C684.LazyDefault
