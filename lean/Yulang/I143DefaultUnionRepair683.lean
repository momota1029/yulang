import Yulang.I143EndpointPipeline683

/-! Try the exact distributive identity before asking the source union for a
flat layout. The authored term and both authored fallback references remain
unchanged; only the comparison view contains duplicates of the fallback. -/
namespace Yulang.I143.C683.DefaultUnionRepair

open C682 WidthPiece
open CommonEffectRequestGeneration (localEnv)
open Yulang.Core.PresenceGeneration (TyTerm)
open SpinePiece (Piece)

variable {n : Nat} {α : Type}

private theorem not_true {b : Bool} : b ≠ true → b = false := by cases b <;> simp

def fill (l : Nat) (s : Source n α) (f : Piece n α) :
    {t : Source n α // t.code = .recordDefault l s.code f.term} :=
  if h : l ∈ s.normal.labels then ⟨present l s f.term h,rfl⟩
  else if mode : s.normal.closed = true then ⟨missingClosed l s f h mode,rfl⟩
  else ⟨missingOpen l s f.term h (not_true mode),rfl⟩

def applyUnion (l : Nat) (a b : Source n α) (f : Piece n α) :
    Option {s : Source n α // s.code = .recordDefault l (.union a.code b.code) f.term} := do
  let t ← OverlapMerge.merge (fill l a f).val (fill l b f).val
  let z : Source n α := {
    code := .recordDefault l (.union a.code b.code) f.term
    normal := t.val.normal
    view := fun e v => by
      have h := t.val.view e v
      have eq : t.val.code = .union (.recordDefault l a.code f.term) (.recordDefault l b.code f.term) := by
        calc
          _ = _ := t.property
          _ = _ := by simp only [(fill l a f).property,(fill l b f).property]
      rw [eq] at h
      exact Common.equivalent_trans
        (LatticeDefault.default_union l (a.code.eval Common.model (localEnv e v))
         (b.code.eval Common.model (localEnv e v)) (f.term.eval Common.model (localEnv e v))) h
  }
  some ⟨z,rfl⟩

end Yulang.I143.C683.DefaultUnionRepair
