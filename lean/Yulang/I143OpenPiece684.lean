import Yulang.I143OpenDefault684
import Yulang.I143MixedResume684
import Yulang.I143UniversalUnionMesh684

/-! An exact source-backed profile. The authored type remains unchanged;
only its certified comparison view is assembled from separate channels. -/
namespace Yulang.I143.C684.OpenPiece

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
  sub : ∀ l ∈ mandatory, l ∈ constrained
  cells : Nat → Piece n α

def Layout.env (p : Layout n α) (e : α → Computation) :=
  OpenOnly.profile p.mandatory p.constrained p.sub (fun l => (p.cells l).den e)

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
    (.union (flatTerm false (fun l => (p.cells l).pol b) p.constrained) .exactEmpty)

theorem Layout.low (p : Layout n α) (e : α → Computation) :
    (p.pole false).eval Common.model e = (p.env e).lower := by
  simp only [Layout.pole,TyTerm.eval,flat_interp,Piece.low,Layout.env,OpenOnly.profile,OpenOnly.concrete]
  rfl

theorem Layout.high (p : Layout n α) (e : α → Computation) :
    (p.pole true).eval Common.model e = (p.env e).upper := by
  simp only [Layout.pole,TyTerm.eval,flat_interp,Piece.hi,Layout.env,OpenOnly.profile,OpenOnly.concrete]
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
  constrained := a.labels
  sub := MixedUnion.sub a.labels b.labels
  cells l := lookup fallback mesh.rows l

theorem make_view (a b : WidthPiece.Layout n α) (ha : a.closed = false) (hb : b.closed = true)
    (mesh : UniversalUnionMesh.Mesh (weakRows a) (weakRows b) (a.labels ++ b.labels))
    (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent (.union ((a.den e).value ls) ((b.den e).value ls))
      (((makeLayout a b mesh).env e).value ls) := by
  rw [a.value,b.value,ha,hb]
  let p := a.payload e ls
  let q := b.payload e ls
  have left := WidthRaw.concrete_view false p
  have right := WidthRaw.concrete_view true q
  rw [a.labels_payload] at left
  rw [b.labels_payload] at right
  let m := OpenOverlap.overlap a.labels b.labels
  let c := a.labels
  have h : ∀ l ∈ m ++ c,
      ((lookup fallback mesh.rows l).den e).value ls =
      OpenMeet.blend (.union · ·) a.labels b.labels (lookup .top p) (lookup .top q) l := by
    intro l mem
    have equation :
      (lookup fallback mesh.rows l).term =
        OpenMeet.blend (.union · ·) a.labels b.labels
          (fun j => (lookup fallback (weakRows a) j).term) (fun j => (lookup fallback (weakRows b) j).term) l :=
      by
        have hit := List.mem_append_left b.labels ((List.mem_append.mp mem).elim (MixedUnion.sub a.labels b.labels l) id)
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
  have middle := MixedUnion.concrete_exact a.labels b.labels (lookup .top p) (lookup .top q)
  have same := MixedUnion.payload_change m c _ _ h
  change Common.Equivalent (.union (WidthRaw.concrete false p) (WidthRaw.concrete true q))
    (OpenOnly.concrete (fun l => ((lookup fallback mesh.rows l).den e).value ls) m c)
  rw [same]
  exact Common.equivalent_trans
    ⟨Common.common_union_mono left.1 right.1,Common.common_union_mono left.2 right.2⟩ middle

def merge (a b : WidthPiece.Source n α) :
    Option {s : Source n α // s.code = .union a.code b.code} :=
  if ha : a.normal.closed = false then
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
  sub := OpenPush.push_sub l p.mandatory p.constrained p.sub
  cells := OpenPush.overwrite l f p.cells

theorem Layout.pushed_value (p : Layout n α) (l : Nat) (f : Piece n α) (e : α → Computation)
    (ls : Fin n → Ty) :
    Common.Equivalent (Common.record l ((f.den e).value ls) ((p.env e).value ls))
      (((p.push l f).env e).value ls) := by
  let payload : Nat → Ty := fun j => ((p.cells j).den e).value ls
  let head := (f.den e).value ls
  have k := OpenPush.concrete_exact l payload head p.mandatory p.constrained p.sub
  have eq : (fun j => (((p.push l f).cells j).den e).value ls) =
      OpenPush.overwrite l head payload := by
    funext j; by_cases h : j = l <;> simp [Layout.push,OpenPush.overwrite,h,payload,head]
  change Common.Equivalent (Common.record l head (OpenOnly.concrete payload p.mandatory p.constrained))
    (OpenOnly.concrete (fun j => (((p.push l f).cells j).den e).value ls) (l :: p.mandatory) (l :: p.constrained))
  rw [eq]
  exact k

def missing (l : Nat) (s : Source n α) (f : TyTerm (α ⊕ Fin n)) (abs : l ∉ s.normal.constrained) : Source n α where
  code := .recordDefault l s.code f
  normal := s.normal.push l fallback
  view e ls := by
    let f' := f.eval Common.model (localEnv e ls)
    have base := Common.common_default_congr l (s.view e ls) ⟨Common.subtype_refl f',Common.subtype_refl f'⟩
    have target := OpenDefault.concrete_exact s.normal.mandatory s.normal.constrained l
      (fun j => ((s.normal.cells j).den e).value ls) f' s.normal.sub abs
    exact Common.equivalent_trans base (Common.equivalent_trans target (s.normal.pushed_value l fallback e ls))

private theorem union_comm (a b : Ty) : Common.Equivalent (.union a b) (.union b a) := by
  have l := (Common.common_union_is_join a b (.union a b)).mp (Common.subtype_refl _)
  have r := (Common.common_union_is_join b a (.union b a)).mp (Common.subtype_refl _)
  exact ⟨(Common.common_union_is_join a b _).mpr ⟨r.2,r.1⟩,
    (Common.common_union_is_join b a _).mpr ⟨l.2,l.1⟩⟩

def either (a b : WidthPiece.Source n α) :
    Option {p : Source n α // p.code = .union a.code b.code} :=
  (merge a b).orElse fun _ => do
    let z ← merge b a
    let p : Source n α := {
      code := .union a.code b.code
      normal := z.val.normal
      view e ls := by
        have h := z.val.view e ls
        rw [z.property] at h
        exact Common.equivalent_trans (union_comm _ _) h
    }
    some ⟨p,rfl⟩

end Yulang.I143.C684.OpenPiece
