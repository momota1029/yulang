import Yulang.I143SplitDefault684

/-! An exact source-backed profile. The authored type remains unchanged;
only its certified comparison view is assembled from separate channels. -/
namespace Yulang.I143.C684.SplitPiece

open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm)
open C683
open SpinePiece (Piece)
open RawFlat (lookup labels lookup_map)

variable {n : Nat} {α : Type}

structure Layout (n : Nat) (α : Type) where
  mandatory : List Nat
  constrained : List Nat
  sub : ∀ l ∈ constrained, l ∈ mandatory
  cells : Nat → Piece n α

def Layout.env (p : Layout n α) (e : α → Computation) :=
  SplitChannels.envelope p.mandatory p.constrained p.sub (fun l => (p.cells l).den e)

def flatTerm (p : Nat → TyTerm α) : List Nat → TyTerm α
  | [] => .exactEmpty
  | l::ls => .record l (p l) (flatTerm p ls)

theorem flat_interp (p : Nat → TyTerm α) (ls : List Nat) (e : α → Computation) :
    (flatTerm p ls).eval Common.model e =
      WidthTable.concrete true (fun j => (p j).eval Common.model e) ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change Common.record l ((p l).eval Common.model e) ((flatTerm p ls).eval Common.model e) = _
    rw [ih]
    rfl

def Layout.pole (p : Layout n α) (b : Bool) : TyTerm α :=
  .inter (flatTerm (fun l => (p.cells l).pol b) p.mandatory)
    (flatTerm (fun l => (p.cells l).pol b) p.constrained)

theorem Layout.low (p : Layout n α) (e : α → Computation) :
    (p.pole false).eval Common.model e = (p.env e).lower := by
  simp only [Layout.pole,TyTerm.eval,flat_interp,Piece.low,Layout.env,SplitChannels.envelope,SplitChannels.concrete]
  rfl

theorem Layout.high (p : Layout n α) (e : α → Computation) :
    (p.pole true).eval Common.model e = (p.env e).upper := by
  simp only [Layout.pole,TyTerm.eval,flat_interp,Piece.hi,Layout.env,SplitChannels.envelope,SplitChannels.concrete]
  rfl

structure Source (n : Nat) (α : Type) where
  code : TyTerm (α ⊕ Fin n)
  normal : Layout n α
  view : ∀ e ls, Common.Equivalent (code.eval Common.model (localEnv e ls)) ((normal.env e).value ls)

def Source.asPiece (p : Source n α) : Piece n α where
  term := p.code
  pol := p.normal.pole
  den e := FlatEnvelope.transport (p.normal.env e)
    (fun ls => p.code.eval Common.model (localEnv e ls)) (p.normal.env e).lower (p.normal.env e).upper
    (p.view e) ⟨Common.subtype_refl _,Common.subtype_refl _⟩ ⟨Common.subtype_refl _,Common.subtype_refl _⟩
  learned := true
  interp _ _ := rfl
  low := p.normal.low
  hi := p.normal.high

private def fallback : Piece n α := LayeredOpen.topPiece

private theorem lookup_payload (p : WidthPiece.Layout n α) (e : α → Computation)
    (ls : Fin n → Ty) (l : Nat) :
    lookup .top (p.payload e ls) l = ((lookup fallback p.rows l).den e).value ls :=
  lookup_map (fun p : Piece n α => (p.den e).value ls) fallback p.rows l

def makeLayout (a b : WidthPiece.Layout n α)
    (mesh : OpenMeetMerge.Mesh a.rows b.rows (a.labels ++ b.labels)) : Layout n α where
  mandatory := a.labels ++ b.labels
  constrained := OpenOverlap.overlap a.labels b.labels
  sub := ClosedSplit.sub a.labels b.labels
  cells l := lookup fallback mesh.rows l

theorem make_view (a b : WidthPiece.Layout n α) (ha : a.closed = true) (hb : b.closed = true)
    (mesh : OpenMeetMerge.Mesh a.rows b.rows (a.labels ++ b.labels))
    (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent (.inter ((a.den e).value ls) ((b.den e).value ls))
      (((makeLayout a b mesh).env e).value ls) := by
  rw [a.value,b.value,ha,hb]
  let p := a.payload e ls
  let q := b.payload e ls
  have left := WidthRaw.concrete_view true p
  have right := WidthRaw.concrete_view true q
  rw [a.labels_payload] at left
  rw [b.labels_payload] at right
  let m := a.labels ++ b.labels
  let c := OpenOverlap.overlap a.labels b.labels
  have h : ∀ l ∈ m,
      ((lookup fallback mesh.rows l).den e).value ls =
      OpenMeet.blend (.inter · ·) a.labels b.labels (lookup .top p) (lookup .top q) l := by
    intro l mem
    have equation :
      (lookup fallback mesh.rows l).term =
        OpenMeet.blend (.inter · ·) a.labels b.labels
          (fun j => (lookup fallback a.rows j).term) (fun j => (lookup fallback b.rows j).term) l :=
      mesh.provides l mem
    change ((lookup fallback mesh.rows l).den e).value ls =
      OpenMeet.blend (.inter · ·) a.labels b.labels (lookup .top (a.payload e ls))
        (lookup .top (b.payload e ls)) l
    rw [← Piece.interp, equation]
    by_cases ma : l ∈ a.labels <;> by_cases mb : l ∈ b.labels <;>
      simp [OpenMeet.blend,ma,mb,lookup_payload,← Piece.interp] <;> rfl
  have middle := ClosedSplit.concrete_exact a.labels b.labels (lookup .top p) (lookup .top q)
  have same := ClosedSplit.payload_change m c (ClosedSplit.sub a.labels b.labels) _ _ h
  change Common.Equivalent (.inter (WidthRaw.concrete true p) (WidthRaw.concrete true q))
    (SplitChannels.concrete (fun l => ((lookup fallback mesh.rows l).den e).value ls) m c)
  rw [same]
  exact Common.equivalent_trans
    ⟨Common.common_inter_mono left.1 right.1,Common.common_inter_mono left.2 right.2⟩ middle

def merge (a b : WidthPiece.Source n α) :
    Option {s : Source n α // s.code = .inter a.code b.code} :=
  if ha : a.normal.closed = true then
    if hb : b.normal.closed = true then do
      let mesh ← OpenMeetMerge.mesh a.normal.rows b.normal.rows (a.normal.labels ++ b.normal.labels)
      let s : Source n α := {
        code := .inter a.code b.code
        normal := makeLayout a.normal b.normal mesh
        view := fun e ls =>
          Common.equivalent_trans
            ⟨Common.common_inter_mono (a.view e ls).1 (b.view e ls).1,
              Common.common_inter_mono (a.view e ls).2 (b.view e ls).2⟩
            (make_view a.normal b.normal ha hb mesh e ls)
      }
      some ⟨s,rfl⟩
    else none
  else none

def Layout.push (p : Layout n α) (l : Nat) (f : Piece n α) : Layout n α where
  mandatory := l :: p.mandatory
  constrained := l :: p.constrained
  sub j h := (List.mem_cons.mp h).elim
    (fun eq => eq ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem _ (p.sub j h))
  cells j := if j = l then f else p.cells j

theorem Layout.pushed_value (p : Layout n α) (l : Nat) (f : Piece n α) (e : α → Computation)
    (ls : Fin n → Ty) (abs : l ∉ p.mandatory) :
    Common.Equivalent (Common.record l ((f.den e).value ls) ((p.env e).value ls))
      (((p.push l f).env e).value ls) := by
  let a : Nat → Ty := fun j => ((p.cells j).den e).value ls
  let b : Nat → Ty := fun j => (((p.push l f).cells j).den e).value ls
  let k := (f.den e).value ls
  have eq : ∀ j ∈ p.mandatory, b j = a j := by
    intro j found
    have h : j ≠ l := fun eq => abs (eq ▸ found)
    simp [a,b,Layout.push,h]
  have head : b l = k := by simp [b,k,Layout.push]
  have lm := WidthUnionView.concrete_pointwise true p.mandatory b a eq
  have lc := WidthUnionView.concrete_pointwise true p.constrained b a (fun j h => eq j (p.sub j h))
  change Common.Equivalent
    (Common.record l k (.inter (WidthTable.concrete true a p.mandatory)
      (WidthTable.concrete true a p.constrained)))
    (.inter (Common.record l (b l) (WidthTable.concrete true b p.mandatory))
      (Common.record l (b l) (WidthTable.concrete true b p.constrained)))
  rw [head,lm,lc]
  exact SplitDefault.record_inter l k _ _

def missing (l : Nat) (s : Source n α) (f : Piece n α) (abs : l ∉ s.normal.mandatory) : Source n α where
  code := .recordDefault l s.code f.term
  normal := s.normal.push l f
  view e ls := by
    have base := s.view e ls
    have move := Common.common_default_congr l base ⟨Common.subtype_refl ((f.den e).value ls),Common.subtype_refl ((f.den e).value ls)⟩
    have target := SplitDefault.concrete_missing l s.normal.mandatory s.normal.constrained s.normal.sub abs
        (fun j => ((s.normal.cells j).den e).value ls) ((f.den e).value ls)
    change Common.Equivalent (Common.recordDefault l (s.code.eval Common.model (localEnv e ls))
      (f.term.eval Common.model (localEnv e ls))) _
    rw [f.interp]
    exact Common.equivalent_trans move (Common.equivalent_trans target (s.normal.pushed_value l f e ls abs))

end Yulang.I143.C684.SplitPiece
