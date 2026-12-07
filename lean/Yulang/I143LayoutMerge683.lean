import Yulang.I143WidthUnionView683

/-! Merge the *effective* equal-label layout, taking the first payload
from each source. This is an optional checker, never a general
lattice rewriting rule. -/
namespace Yulang.I143.C683.LayoutMerge

open Yulang.I143.C682
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open SpinePiece (Piece)
open WidthPiece (Layout Source)
open RawFlat (labels lookup lookup_map)

variable {n : Nat} {α : Type}

private def top : Piece n α := LayeredOpen.topPiece

structure Mesh (left right : List (Nat × Piece n α)) (asked : List Nat) where
  rows : List (Nat × Piece n α)
  keys : labels rows = asked
  provides : ∀ l ∈ asked, (lookup top rows l).term =
    .union (lookup top left l).term (lookup top right l).term

def mesh (left right : List (Nat × Piece n α)) : (asked : List Nat) → Option (Mesh left right asked)
  | [] => some ⟨[],rfl,by simp⟩
  | k::ls => do
    let head ← UnionFrame.merge (lookup top left k) (lookup top right k)
    let tail ← mesh left right ls
    some ⟨(k,head.val)::tail.rows,congrArg (List.cons k) tail.keys,by
      intro l m
      rcases List.mem_cons.mp m with rfl | ml
      · simpa [lookup] using head.property
      · by_cases h : l = k
        · subst l
          simpa [lookup] using head.property
        · simpa only [lookup,ite_eq_right h] using tail.provides l ml⟩

def cover (a b : List Nat) : Bool := a.all (fun k => decide (k ∈ b))

theorem cover_exact (a b : List Nat) :
    cover a b = true ↔ ∀ k ∈ a, k ∈ b := by
  simp only [cover,List.all_eq_true,decide_eq_true_eq]

private theorem lookup_payload (v : Layout n α) (e : α → Computation) (ls : Fin n → Ty) (l : Nat) :
    lookup .top (v.payload e ls) l = ((lookup top v.rows l).den e).value ls :=
  lookup_map (fun p : Piece n α => (p.den e).value ls) top v.rows l

theorem same_view (a b : Layout n α) (same : ∀ l, l ∈ a.labels ↔ l ∈ b.labels)
    (out : Mesh a.rows b.rows a.labels) (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent (.union ((a.den e).value ls) ((b.den e).value ls))
      (((⟨a.closed && b.closed,out.rows⟩ : Layout n α).den e).value ls) := by
  let c : Layout n α := ⟨a.closed && b.closed,out.rows⟩
  let p := a.payload e ls
  let q := b.payload e ls
  let z := c.payload e ls
  have w : RawFlat.labels p = a.labels := a.labels_payload e ls
  have y : RawFlat.labels q = b.labels := b.labels_payload e ls
  have zz : RawFlat.labels z = a.labels := by
    rw [c.labels_payload e ls]
    exact out.keys
  have hb : ∀ l ∈ a.labels, lookup .top z l = .union (lookup .top p l) (lookup .top q l) := by
    intro l m
    change lookup .top (c.payload e ls) l = .union (lookup .top (a.payload e ls) l) (lookup .top (b.payload e ls) l)
    rw [lookup_payload,lookup_payload,lookup_payload]
    rw [← Piece.interp,← Piece.interp,← Piece.interp]
    change (lookup top out.rows l).term.eval Common.model (localEnv e ls) =
      .union ((lookup top a.rows l).term.eval Common.model (localEnv e ls))
        ((lookup top b.rows l).term.eval Common.model (localEnv e ls))
    rw [out.provides l m]; rfl
  change Common.Equivalent (.union ((a.den e).value ls) ((b.den e).value ls)) ((c.den e).value ls)
  rw [a.value,b.value,c.value]
  change Common.Equivalent (.union (WidthRaw.concrete a.closed p) (WidthRaw.concrete b.closed q))
    (WidthRaw.concrete (a.closed && b.closed) z)
  have aa := WidthRaw.concrete_view a.closed p
  have bb := WidthRaw.concrete_view b.closed q
  rw [w] at aa
  rw [y] at bb
  have step₁ := WidthUnionView.concrete_join a.closed b.closed a.labels b.labels same
    (lookup .top p) (lookup .top q)
  have step₂ := WidthUnionView.concrete_pointwise (a.closed && b.closed) a.labels _ _ hb
  have step₃ := WidthRaw.concrete_view (a.closed && b.closed) z
  rw [zz] at step₃
  rw [← step₂] at step₁
  exact Common.equivalent_trans
      ⟨Common.common_union_mono aa.1 bb.1,Common.common_union_mono aa.2 bb.2⟩
      (Common.equivalent_trans step₁ ⟨step₃.2,step₃.1⟩)

def merge (a b : Source n α) : Option {c : Source n α // c.code = .union a.code b.code} :=
  if ha : cover a.normal.labels b.normal.labels then
    if hb : cover b.normal.labels a.normal.labels then do
      let out ← mesh a.normal.rows b.normal.rows a.normal.labels
      let c : Source n α := {
        code := .union a.code b.code
        normal := ⟨a.normal.closed && b.normal.closed,out.rows⟩
        view := fun e ls =>
          have A := a.view e ls
          have B := b.view e ls
          have aligned := same_view a.normal b.normal
            (fun k => ⟨cover_exact _ _ |>.mp ha k,cover_exact _ _ |>.mp hb k⟩) out e ls
          Common.equivalent_trans
            ⟨Common.common_union_mono A.1 B.1,Common.common_union_mono A.2 B.2⟩ aligned
      }
      some ⟨c,rfl⟩
    else none
  else none

end Yulang.I143.C683.LayoutMerge
