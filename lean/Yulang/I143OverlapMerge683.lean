import Yulang.I143OpenOverlap683
import Yulang.I143LayoutMerge683

/-! Merge just the common labels if every unilateral label sees open absence on the other side. -/
namespace Yulang.I143.C683.OverlapMerge

open Yulang.I143.C682
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open SpinePiece (Piece)
open WidthPiece (Layout Source)
open RawFlat (labels lookup lookup_map)

variable {n : Nat} {α : Type}

private def top : Piece n α := LayeredOpen.topPiece

open LayoutMerge (Mesh mesh cover cover_exact)

private theorem lookup_payload (v : Layout n α) (e : α → Computation) (ls : Fin n → Ty) (l : Nat) :
    lookup .top (v.payload e ls) l = ((lookup top v.rows l).den e).value ls :=
  lookup_map (fun p : Piece n α => (p.den e).value ls) top v.rows l

theorem same_view (a b : Layout n α) (ok : OpenOverlap.Compatible a.closed b.closed a.labels b.labels)
    (out : Mesh a.rows b.rows (OpenOverlap.overlap a.labels b.labels)) (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent (.union ((a.den e).value ls) ((b.den e).value ls))
      (((⟨a.closed && b.closed,out.rows⟩ : Layout n α).den e).value ls) := by
  let c : Layout n α := ⟨a.closed && b.closed,out.rows⟩
  let p := a.payload e ls
  let q := b.payload e ls
  let z := c.payload e ls
  have w : RawFlat.labels p = a.labels := a.labels_payload e ls
  have y : RawFlat.labels q = b.labels := b.labels_payload e ls
  have zz : RawFlat.labels z = OpenOverlap.overlap a.labels b.labels := by
    rw [c.labels_payload e ls]
    exact out.keys
  have hb : ∀ l ∈ OpenOverlap.overlap a.labels b.labels, lookup .top z l = .union (lookup .top p l) (lookup .top q l) := by
    intro l m
    change lookup .top (c.payload e ls) l = .union (lookup .top (a.payload e ls) l) (lookup .top (b.payload e ls) l)
    rw [lookup_payload,lookup_payload,lookup_payload]
    rw [← Piece.interp,← Piece.interp,← Piece.interp]
    change (lookup top out.rows l).term.eval Common.model (localEnv e ls) =
      .union ((lookup top a.rows l).term.eval Common.model (localEnv e ls))
        ((lookup top b.rows l).term.eval Common.model (localEnv e ls))
    have h : (lookup top out.rows l).term = .union (lookup top a.rows l).term (lookup top b.rows l).term := out.provides l m
    rw [h]; rfl
  change Common.Equivalent (.union ((a.den e).value ls) ((b.den e).value ls)) ((c.den e).value ls)
  rw [a.value,b.value,c.value]
  change Common.Equivalent (.union (WidthRaw.concrete a.closed p) (WidthRaw.concrete b.closed q))
    (WidthRaw.concrete (a.closed && b.closed) z)
  have aa := WidthRaw.concrete_view a.closed p
  have bb := WidthRaw.concrete_view b.closed q
  rw [w] at aa
  rw [y] at bb
  have step₁ := OpenOverlap.concrete_join a.closed b.closed a.labels b.labels ok
    (lookup .top p) (lookup .top q)
  have step₂ := WidthUnionView.concrete_pointwise (a.closed && b.closed) (OpenOverlap.overlap a.labels b.labels) _ _ hb
  have step₃ := WidthRaw.concrete_view (a.closed && b.closed) z
  rw [zz] at step₃
  rw [← step₂] at step₁
  exact Common.equivalent_trans
      ⟨Common.common_union_mono aa.1 bb.1,Common.common_union_mono aa.2 bb.2⟩
      (Common.equivalent_trans step₁ ⟨step₃.2,step₃.1⟩)

def merge (a b : Source n α) : Option {c : Source n α // c.code = .union a.code b.code} :=
  if ha : !b.normal.closed || cover a.normal.labels b.normal.labels then
    if hb : !a.normal.closed || cover b.normal.labels a.normal.labels then do
      let out ← mesh a.normal.rows b.normal.rows (OpenOverlap.overlap a.normal.labels b.normal.labels)
      let c : Source n α := {
        code := .union a.code b.code
        normal := ⟨a.normal.closed && b.normal.closed,out.rows⟩
        view := fun e ls =>
          have A := a.view e ls
          have B := b.view e ls
          have aligned := same_view a.normal b.normal
            (by
              constructor
              · intro mode; rw [mode] at hb; exact (cover_exact _ _).mp (by simpa using hb)
              · intro mode; rw [mode] at ha; exact (cover_exact _ _).mp (by simpa using ha)) out e ls
          Common.equivalent_trans
            ⟨Common.common_union_mono A.1 B.1,Common.common_union_mono A.2 B.2⟩ aligned
      }
      some ⟨c,rfl⟩
    else none
  else none

end Yulang.I143.C683.OverlapMerge
