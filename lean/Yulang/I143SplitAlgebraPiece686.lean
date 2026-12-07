import Yulang.I143SplitOpenAlgebra686

namespace Yulang.I143.C686.SplitAlgebraPiece
open C684
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Computation localEnv)
open UniversalPiece (Piece)
open SplitOpenPiece (Layout Source Columns certify)
open SplitOpenAlgebra (Tables binary merge regular wellFormed)

variable {n : Nat} {α : Type}

def tie (s : OpenPiece.Source n α) : Source n α where
  code := s.code
  normal := ⟨s.normal.mandatory,s.normal.constrained,s.normal.sub,s.normal.cells,s.normal.cells,
    fun l _ e ls => Common.subtype_refl (((s.normal.cells l).den e).value ls)⟩
  view := s.view

def tables (L : Layout n α) (f : Piece n α → A) : Tables A :=
  ⟨L.m,L.c,fun l => f (L.required l),fun l => f (L.optional l),L.nested⟩

def mergeSyntax (op : Bool) (A B : Layout n α) : Tables (TyTerm (α ⊕ Fin n)) :=
  merge op (.union · ·) (.inter · ·) (tables A Piece.term) (tables B Piece.term)

def mergeValue (op : Bool) (A B : Layout n α) (e : α → Computation) (ls : Fin n → Common.Ty) :
    Tables Common.Ty :=
  merge op (.union · ·) (.inter · ·)
    (tables A (fun t => (t.den e).value ls)) (tables B (fun t => (t.den e).value ls))

theorem required_eval (op : Bool) (A B : Layout n α) (l : Nat) (e : α → Computation) (ls : Fin n → Common.Ty) :
    ((mergeSyntax op A B).required l).eval Common.model (localEnv e ls) = (mergeValue op A B e ls).required l := by
  cases op with
  | false =>
    unfold mergeSyntax mergeValue merge SplitOpenAlgebra.mergeMeet tables
    simp only [Bool.false_eq_true,ite_false]
    rw [SplitOpenPiece.walk_eval]
    simp only [Piece.interp]
    rfl
  | true =>
    unfold mergeSyntax mergeValue merge SplitOpenAlgebra.mergeJoin tables
    simp only [ite_true,TyTerm.eval,Piece.interp]
    rfl

theorem optional_eval (op : Bool) (A B : Layout n α) (l : Nat) (e : α → Computation) (ls : Fin n → Common.Ty) :
    ((mergeSyntax op A B).optional l).eval Common.model (localEnv e ls) = (mergeValue op A B e ls).optional l := by
  cases op with
  | false =>
    unfold mergeSyntax mergeValue merge SplitOpenAlgebra.mergeMeet tables
    simp only [Bool.false_eq_true,ite_false]
    rw [SplitOpenPiece.walk_eval]
    simp only [Piece.interp]
    rfl
  | true =>
    unfold mergeSyntax mergeValue merge SplitOpenAlgebra.mergeJoin tables
    simp only [ite_true,TyTerm.eval,Piece.interp]
    rfl

theorem same_m (op : Bool) (A B : Layout n α) (e : α → Computation) (ls : Fin n → Common.Ty) :
    (mergeSyntax op A B).m = (mergeValue op A B e ls).m := by cases op <;> rfl
theorem same_c (op : Bool) (A B : Layout n α) (e : α → Computation) (ls : Fin n → Common.Ty) :
    (mergeSyntax op A B).c = (mergeValue op A B e ls).c := by cases op <;> rfl

def layout (op : Bool) (A B : Layout n α)
    (r : Columns (mergeSyntax op A B).required (mergeSyntax op A B).m)
    (o : Columns (mergeSyntax op A B).optional (mergeSyntax op A B).c) : Layout n α where
  m := (mergeSyntax op A B).m
  c := (mergeSyntax op A B).c
  nested := (mergeSyntax op A B).nested
  required := r.cell
  optional := o.cell
  ordered l hit e ls := by
    have opc := (mergeSyntax op A B).nested l hit
    rw [← (r.cell l).interp,r.exact l hit,required_eval,← (o.cell l).interp,o.exact l opc,optional_eval]
    have good : wellFormed (mergeValue op A B e ls) :=
      SplitOpenAlgebra.merged_wellFormed op _ _ (fun l h => A.ordered l h e ls) (fun l h => B.ordered l h e ls)
    exact good l (same_m op A B e ls ▸ hit)

theorem layout_value (op : Bool) (A B : Layout n α)
    (r : Columns (mergeSyntax op A B).required (mergeSyntax op A B).m)
    (o : Columns (mergeSyntax op A B).optional (mergeSyntax op A B).c)
    (e : α → Computation) (ls : Fin n → Common.Ty) :
    (((layout op A B r o).env e).value ls) = regular (mergeValue op A B e ls) := by
  change SplitOpenMeet.concrete (fun l => ((r.cell l).den e).value ls)
    (fun l => ((o.cell l).den e).value ls) (mergeSyntax op A B).m (mergeSyntax op A B).c = _
  let L := mergeSyntax op A B
  let V := mergeValue op A B e ls
  have req : C683.WidthTable.concrete false (fun l => ((r.cell l).den e).value ls) L.m =
      C683.WidthTable.concrete false V.required L.m :=
    C683.WidthUnionView.concrete_pointwise false L.m _ _ (fun l h => by
      rw [← (r.cell l).interp,r.exact l h,required_eval])
  have opt : C683.WidthTable.concrete false (fun l => ((o.cell l).den e).value ls) L.c =
      C683.WidthTable.concrete false V.optional L.c :=
    C683.WidthUnionView.concrete_pointwise false L.c _ _ (fun l h => by
      rw [← (o.cell l).interp,o.exact l h,optional_eval])
  unfold SplitOpenMeet.concrete regular
  rw [req,opt]
  rw [same_m op A B e ls,same_c op A B e ls]
  rfl

theorem tracks_binary (op : Bool) (a b : Source n α) (e : α → Computation) (ls : Fin n → Common.Ty) :
    Common.Equivalent ((binary op (.union · ·) (.inter · ·) a.code b.code).eval Common.model (localEnv e ls))
      (binary op (.union · ·) (.inter · ·) ((a.normal.env e).value ls) ((b.normal.env e).value ls)) := by
  cases op with
  | false => exact ⟨Common.common_inter_mono (a.view e ls).1 (b.view e ls).1,
      Common.common_inter_mono (a.view e ls).2 (b.view e ls).2⟩
  | true => exact ⟨Common.common_union_mono (a.view e ls).1 (b.view e ls).1,
      Common.common_union_mono (a.view e ls).2 (b.view e ls).2⟩

def combine (op : Bool) (a b : Source n α) :
    Option {z : Source n α // z.code = binary op (.union · ·) (.inter · ·) a.code b.code} := do
  let rr ← certify (mergeSyntax op a.normal b.normal).required (mergeSyntax op a.normal b.normal).m
  let oo ← certify (mergeSyntax op a.normal b.normal).optional (mergeSyntax op a.normal b.normal).c
  let z : Source n α :=
    { code := binary op (.union · ·) (.inter · ·) a.code b.code
      normal := layout op a.normal b.normal rr oo
      view := fun e ls => by
        rw [layout_value]
        exact Common.equivalent_trans (tracks_binary op a b e ls)
          (SplitOpenAlgebra.concrete_exact op _ _ (fun l h => a.normal.ordered l h e ls)
            (fun l h => b.normal.ordered l h e ls)) }
  pure ⟨z,rfl⟩

end Yulang.I143.C686.SplitAlgebraPiece
