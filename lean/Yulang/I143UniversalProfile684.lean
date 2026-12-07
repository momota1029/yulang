import Yulang.I143OptionalPush684
import Yulang.I143UniversalUnionMesh684

/-! An exact source-backed profile. The authored type remains unchanged;
only its certified comparison view is assembled from separate channels. -/
namespace Yulang.I143.C684.UniversalProfile

open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm)
open C683
open UniversalPiece (Piece)
open RawFlat (lookup labels lookup_map)

variable {n : Nat} {α : Type}

structure Layout (n : Nat) (α : Type) where
  mandatory : List Nat
  constrained : List Nat
  cells : Nat → Piece n α

def Layout.env (p : Layout n α) (e : α → Computation) :=
  UniversalEnvelope.profile p.mandatory p.constrained (fun l => (p.cells l).den e)

def flatTerm (closed : Bool) (p : Nat → TyTerm α) : List Nat → TyTerm α
  | [] => if closed then .exactEmpty else .emptyRecord
  | l::ls => .record l (p l) (flatTerm closed p ls)

theorem flat_interp (closed : Bool) (p : Nat → TyTerm α) (ls : List Nat) (e : α → Computation) :
    (flatTerm closed p ls).eval Common.model e =
      WidthTable.concrete closed (fun j => (p j).eval Common.model e) ls := by
  induction ls with
  | nil => cases closed <;> rfl
  | cons l ls ih =>
    change Common.record l ((p l).eval Common.model e) ((flatTerm closed p ls).eval Common.model e) = _
    rw [ih]
    rfl

def Layout.pole (p : Layout n α) (b : Bool) : TyTerm α :=
  .inter (flatTerm false (fun l => (p.cells l).pol b) p.mandatory)
    (.union (flatTerm true (fun l => (p.cells l).pol b) p.constrained) .exactEmpty)

theorem Layout.low (p : Layout n α) (e : α → Computation) :
    (p.pole false).eval Common.model e = (p.env e).lower := by
  simp only [Layout.pole,TyTerm.eval,flat_interp,Piece.low,Layout.env,UniversalEnvelope.profile,OptionalOnly.concrete]
  rfl

theorem Layout.high (p : Layout n α) (e : α → Computation) :
    (p.pole true).eval Common.model e = (p.env e).upper := by
  simp only [Layout.pole,TyTerm.eval,flat_interp,Piece.hi,Layout.env,UniversalEnvelope.profile,OptionalOnly.concrete]
  rfl

structure Source (n : Nat) (α : Type) where
  code : TyTerm (α ⊕ Fin n)
  normal : Layout n α
  view : ∀ e ls, Common.Equivalent (code.eval Common.model (localEnv e ls)) ((normal.env e).value ls)

def Source.asPiece (p : Source n α) : Piece n α where
  term := p.code
  pol := p.normal.pole
  den e := UniversalEnvelope.transport (p.normal.env e)
    (fun ls => p.code.eval Common.model (localEnv e ls)) (p.view e)
  interp _ _ := rfl
  low := p.normal.low
  hi := p.normal.high

private def fallback : Piece n α := UniversalPiece.fromTag LayeredOpen.topPiece

def weakRows (p : WidthPiece.Layout n α) : List (Nat × Piece n α) :=
  p.rows.map fun (l,a) => (l,UniversalPiece.fromTag a)

theorem weak_labels (p : WidthPiece.Layout n α) : labels (weakRows p) = p.labels :=
  RawFlat.labels_map _ _

private theorem weak_lookup (p : WidthPiece.Layout n α) (l : Nat) :
    lookup fallback (weakRows p) l = UniversalPiece.fromTag (lookup LayeredOpen.topPiece p.rows l) :=
  lookup_map UniversalPiece.fromTag LayeredOpen.topPiece p.rows l

private theorem lookup_payload (p : WidthPiece.Layout n α) (e : α → Computation)
    (ls : Fin n → Ty) (l : Nat) :
    lookup .top (p.payload e ls) l = ((lookup fallback (weakRows p) l).den e).value ls := by
  rw [weak_lookup]
  exact lookup_map (fun p : SpinePiece.Piece n α => (p.den e).value ls) LayeredOpen.topPiece p.rows l

def makeLayout (a b : WidthPiece.Layout n α)
    (mesh : UniversalUnionMesh.Mesh (weakRows a) (weakRows b) (a.labels ++ b.labels)) : Layout n α where
  mandatory := OpenOverlap.overlap a.labels b.labels
  constrained := a.labels ++ b.labels
  cells l := lookup fallback mesh.rows l

theorem make_view (a b : WidthPiece.Layout n α) (ha : a.closed = true) (hb : b.closed = true)
    (mesh : UniversalUnionMesh.Mesh (weakRows a) (weakRows b) (a.labels ++ b.labels))
    (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent (.union ((a.den e).value ls) ((b.den e).value ls))
      (((makeLayout a b mesh).env e).value ls) := by
  rw [a.value,b.value,ha,hb]
  let p := a.payload e ls
  let q := b.payload e ls
  have left := WidthRaw.concrete_view true p
  have right := WidthRaw.concrete_view true q
  rw [a.labels_payload] at left
  rw [b.labels_payload] at right
  let m := OpenOverlap.overlap a.labels b.labels
  let c := a.labels ++ b.labels
  have h : ∀ l ∈ m ++ c,
      ((lookup fallback mesh.rows l).den e).value ls =
      OpenMeet.blend (.union · ·) a.labels b.labels (lookup .top p) (lookup .top q) l := by
    intro l mem
    have equation :
      (lookup fallback mesh.rows l).term =
        OpenMeet.blend (.union · ·) a.labels b.labels
          (fun j => (lookup fallback (weakRows a) j).term) (fun j => (lookup fallback (weakRows b) j).term) l :=
      by
        have hit := (List.mem_append.mp mem).elim (fun h => List.mem_append_left _ ((OpenOverlap.mem_overlap a.labels b.labels l).mp h).1) id
        have cert := mesh.provides l hit
        change (lookup fallback mesh.rows l).term =
          OpenMeet.blend (.union · ·) (labels (weakRows a)) (labels (weakRows b))
            (fun j => (lookup fallback (weakRows a) j).term) (fun j => (lookup fallback (weakRows b) j).term) l at cert
        rw [weak_labels,weak_labels] at cert
        exact cert
    change ((lookup fallback mesh.rows l).den e).value ls =
      OpenMeet.blend (.union · ·) a.labels b.labels (lookup .top (a.payload e ls))
        (lookup .top (b.payload e ls)) l
    rw [← Piece.interp, equation]
    by_cases ma : l ∈ a.labels <;> by_cases mb : l ∈ b.labels <;>
      simp [OpenMeet.blend,ma,mb,lookup_payload,← Piece.interp] <;> rfl
  have middle := ClosedUnion.concrete_exact a.labels b.labels (lookup .top p) (lookup .top q)
  have same := ClosedUnion.payload_change m c _ _ h
  change Common.Equivalent (.union (WidthRaw.concrete true p) (WidthRaw.concrete true q))
    (OptionalOnly.concrete (fun l => ((lookup fallback mesh.rows l).den e).value ls) m c)
  rw [same]
  exact Common.equivalent_trans
    ⟨Common.common_union_mono left.1 right.1,Common.common_union_mono left.2 right.2⟩ middle

def merge (a b : WidthPiece.Source n α) :
    Option {s : Source n α // s.code = .union a.code b.code} :=
  if ha : a.normal.closed = true then
    if hb : b.normal.closed = true then do
      let mesh ← UniversalUnionMesh.mesh (weakRows a.normal) (weakRows b.normal) (a.normal.labels ++ b.normal.labels)
      let s : Source n α := {
        code := .union a.code b.code
        normal := makeLayout a.normal b.normal mesh
        view := fun e ls =>
          Common.equivalent_trans
            ⟨Common.common_union_mono (a.view e ls).1 (b.view e ls).1,
              Common.common_union_mono (a.view e ls).2 (b.view e ls).2⟩
            (make_view a.normal b.normal ha hb mesh e ls)
      }
      some ⟨s,rfl⟩
    else none
  else none

def Layout.push (p : Layout n α) (l : Nat) (f : Piece n α) : Layout n α where
  mandatory := l :: p.mandatory
  constrained := l :: p.constrained
  cells := OptionalPush.overwrite l f p.cells

theorem Layout.pushed_value (p : Layout n α) (l : Nat) (f : Piece n α) (e : α → Computation)
    (ls : Fin n → Ty) :
    Common.Equivalent (Common.record l ((f.den e).value ls) ((p.env e).value ls))
      (((p.push l f).env e).value ls) := by
  let payload : Nat → Ty := fun j => ((p.cells j).den e).value ls
  let head := (f.den e).value ls
  have k := OptionalPush.concrete_exact l payload head p.mandatory p.constrained
  have eq : (fun j => (((p.push l f).cells j).den e).value ls) =
      OptionalPush.overwrite l head payload := by
    funext j; by_cases h : j = l <;> simp [Layout.push,OptionalPush.overwrite,h,payload,head]
  change Common.Equivalent (Common.record l head (OptionalOnly.concrete payload p.mandatory p.constrained))
    (OptionalOnly.concrete (fun j => (((p.push l f).cells j).den e).value ls) (l :: p.mandatory) (l :: p.constrained))
  rw [eq]
  exact k

def chosen (l : Nat) (s : Layout n α) (f : Piece n α) : TyTerm (α ⊕ Fin n) :=
  OptionalDefault.select .bottom (.union · ·) s.mandatory s.constrained l (s.cells l).term f.term

def choose (l : Nat) (s : Layout n α) (f : Piece n α) :
    Option {z : Piece n α // z.term = chosen l s f} :=
  if hm : l ∈ s.mandatory then
    if hc : l ∈ s.constrained then some ⟨s.cells l,by simp [chosen,OptionalDefault.select,hm,hc]⟩
    else some ⟨UniversalPiece.fromTag (SpinePiece.reuse (.basic (.fixed .bottom))),by simp [chosen,OptionalDefault.select,hm,hc]; rfl⟩
  else
    if hc : l ∈ s.constrained then do
      let z ← UniversalPiece.endpoint (.union (s.cells l).term f.term)
      some ⟨z.val,by simpa [chosen,OptionalDefault.select,hm,hc] using z.property⟩
    else some ⟨f,by simp [chosen,OptionalDefault.select,hm,hc]⟩

theorem chosen_interp (l : Nat) (s : Layout n α) (f : Piece n α) (e : α → Computation) (ls : Fin n → Ty) :
    (chosen l s f).eval Common.model (localEnv e ls) =
      OptionalDefault.selectTy s.mandatory s.constrained l (((s.cells l).den e).value ls) ((f.den e).value ls) := by
  by_cases hm : l ∈ s.mandatory <;> by_cases hc : l ∈ s.constrained <;>
    simp [chosen,OptionalDefault.selectTy,OptionalDefault.select,hm,hc,TyTerm.eval,Piece.interp] <;> rfl

def fill (l : Nat) (s : Source n α) (f : Piece n α)
    (z : Piece n α) (proof : z.term = chosen l s.normal f) : Source n α where
  code := .recordDefault l s.code f.term
  normal := s.normal.push l z
  view e ls := by
    have base := Common.common_default_congr l (s.view e ls)
        ⟨Common.subtype_refl ((f.den e).value ls),Common.subtype_refl ((f.den e).value ls)⟩
    have target := OptionalDefault.concrete_exact s.normal.mandatory s.normal.constrained l
      (fun j => ((s.normal.cells j).den e).value ls) ((f.den e).value ls)
    have tail := s.normal.pushed_value l z e ls
    have eq : ((z.den e).value ls) =
        OptionalDefault.selectTy s.normal.mandatory s.normal.constrained l
          (((s.normal.cells l).den e).value ls) ((f.den e).value ls) := by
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

end Yulang.I143.C684.UniversalProfile
