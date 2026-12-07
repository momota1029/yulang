import Yulang.I143OpenMeet683
import Yulang.I143InterFrame683
import Yulang.I143LayoutMerge683

/-! Intersect compatible record layouts. A unilateral field keeps its original first payload. -/
namespace Yulang.I143.C683.OpenMeetMerge

open Yulang.I143.C682
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open SpinePiece (Piece)
open WidthPiece (Layout Source)
open RawFlat (labels lookup lookup_map)

variable {n : Nat} {α : Type}

private def top : Piece n α := LayeredOpen.topPiece

private def termAt (left right : List (Nat × Piece n α)) (l : Nat) :=
  OpenMeet.blend (.inter · ·) (labels left) (labels right)
    (fun k => (lookup top left k).term) (fun k => (lookup top right k).term) l

private def choose (left right : List (Nat × Piece n α)) (l : Nat) :
    Option {p : Piece n α // p.term = termAt left right l} :=
  if hl : l ∈ labels left then
    if hr : l ∈ labels right then do
      let p ← InterFrame.merge (lookup top left l) (lookup top right l)
      some ⟨p.val,by simpa [termAt,OpenMeet.blend,hl,hr] using p.property⟩
    else some ⟨lookup top left l,by simp [termAt,OpenMeet.blend,hl,hr]⟩
  else some ⟨lookup top right l,by simp [termAt,OpenMeet.blend,hl]⟩

structure Mesh (left right : List (Nat × Piece n α)) (asked : List Nat) where
  rows : List (Nat × Piece n α)
  keys : labels rows = asked
  provides : ∀ l ∈ asked, (lookup top rows l).term = termAt left right l

def mesh (left right : List (Nat × Piece n α)) : (asked : List Nat) → Option (Mesh left right asked)
  | [] => some ⟨[],rfl,by simp⟩
  | k::ls => do
    let head ← choose left right k
    let tail ← mesh left right ls
    some ⟨(k,head.val)::tail.rows,congrArg (List.cons k) tail.keys,by
      intro l m
      rcases List.mem_cons.mp m with rfl | ml
      · simpa [lookup] using head.property
      · by_cases h : l = k
        · subst l
          simpa [lookup] using head.property
        · simpa only [lookup,ite_eq_right h] using tail.provides l ml⟩

open LayoutMerge (cover cover_exact)

private theorem lookup_payload (v : Layout n α) (e : α → Computation) (ls : Fin n → Ty) (l : Nat) :
    lookup .top (v.payload e ls) l = ((lookup top v.rows l).den e).value ls :=
  lookup_map (fun p : Piece n α => (p.den e).value ls) top v.rows l

theorem same_view (a b : Layout n α) (ok : OpenOverlap.Compatible a.closed b.closed a.labels b.labels)
    (out : Mesh a.rows b.rows (a.labels ++ b.labels)) (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent (.inter ((a.den e).value ls) ((b.den e).value ls))
      (((⟨a.closed || b.closed,out.rows⟩ : Layout n α).den e).value ls) := by
  let c : Layout n α := ⟨a.closed || b.closed,out.rows⟩
  let p := a.payload e ls
  let q := b.payload e ls
  let z := c.payload e ls
  have w : RawFlat.labels p = a.labels := a.labels_payload e ls
  have y : RawFlat.labels q = b.labels := b.labels_payload e ls
  have zz : RawFlat.labels z = a.labels ++ b.labels := by
    rw [c.labels_payload e ls]
    exact out.keys
  have hb : ∀ l ∈ a.labels ++ b.labels, lookup .top z l =
      OpenMeet.blend (.inter · ·) a.labels b.labels (lookup .top p) (lookup .top q) l := by
    intro l m
    change lookup .top (c.payload e ls) l =
      OpenMeet.blend (.inter · ·) a.labels b.labels
        (lookup .top (a.payload e ls)) (lookup .top (b.payload e ls)) l
    rw [lookup_payload]
    rw [← Piece.interp]
    change (lookup top out.rows l).term.eval Common.model (localEnv e ls) = _
    rw [out.provides l m]
    by_cases ma : l ∈ a.labels <;> by_cases mb : l ∈ b.labels <;>
      simp only [termAt,OpenMeet.blend,Layout.labels] at *
    all_goals simp [ma,mb,lookup_payload,← Piece.interp] <;> rfl
  change Common.Equivalent (.inter ((a.den e).value ls) ((b.den e).value ls)) ((c.den e).value ls)
  rw [a.value,b.value,c.value]
  change Common.Equivalent (.inter (WidthRaw.concrete a.closed p) (WidthRaw.concrete b.closed q))
    (WidthRaw.concrete (a.closed || b.closed) z)
  have aa := WidthRaw.concrete_view a.closed p
  have bb := WidthRaw.concrete_view b.closed q
  rw [w] at aa
  rw [y] at bb
  have step₁ := OpenMeet.concrete_meet a.closed b.closed a.labels b.labels ok
    (lookup .top p) (lookup .top q)
  have step₂ := WidthUnionView.concrete_pointwise (a.closed || b.closed) (a.labels ++ b.labels) _ _ hb
  have step₃ := WidthRaw.concrete_view (a.closed || b.closed) z
  rw [zz] at step₃
  rw [← step₂] at step₁
  exact Common.equivalent_trans
      ⟨Common.common_inter_mono aa.1 bb.1,Common.common_inter_mono aa.2 bb.2⟩
      (Common.equivalent_trans step₁ ⟨step₃.2,step₃.1⟩)

def merge (a b : Source n α) : Option {c : Source n α // c.code = .inter a.code b.code} :=
  if ha : !b.normal.closed || cover a.normal.labels b.normal.labels then
    if hb : !a.normal.closed || cover b.normal.labels a.normal.labels then do
      let out ← mesh a.normal.rows b.normal.rows (a.normal.labels ++ b.normal.labels)
      let c : Source n α := {
        code := .inter a.code b.code
        normal := ⟨a.normal.closed || b.normal.closed,out.rows⟩
        view := fun e ls =>
          have A := a.view e ls
          have B := b.view e ls
          have aligned := same_view a.normal b.normal
            (by
              constructor
              · intro mode; rw [mode] at hb; exact (cover_exact _ _).mp (by simpa using hb)
              · intro mode; rw [mode] at ha; exact (cover_exact _ _).mp (by simpa using ha)) out e ls
          Common.equivalent_trans
            ⟨Common.common_inter_mono A.1 B.1,Common.common_inter_mono A.2 B.2⟩ aligned
      }
      some ⟨c,rfl⟩
    else none
  else none

end Yulang.I143.C683.OpenMeetMerge
