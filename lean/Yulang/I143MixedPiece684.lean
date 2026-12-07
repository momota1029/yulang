import Yulang.I143MixedSplit684
import Yulang.I143LazyResume684

namespace Yulang.I143.C684.MixedPiece
open C683 SplitPiece
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm)
open SpinePiece (Piece)
open RawFlat (lookup labels lookup_map)
variable {n : Nat} {α : Type}

private def fallback : Piece n α := LayeredOpen.topPiece

private theorem lookup_payload (p : WidthPiece.Layout n α) (e : α → Computation)
    (ls : Fin n → Ty) (l : Nat) :
    lookup .top (p.payload e ls) l = ((lookup fallback p.rows l).den e).value ls :=
  lookup_map (fun p : Piece n α => (p.den e).value ls) fallback p.rows l

def makeLayout (a b : WidthPiece.Layout n α)
    (mesh : OpenMeetMerge.Mesh a.rows b.rows (a.labels ++ b.labels)) : Layout n α where
  mandatory := a.labels ++ b.labels
  constrained := b.labels
  sub := MixedSplit.sub a.labels b.labels
  cells l := lookup fallback mesh.rows l

theorem make_view (a b : WidthPiece.Layout n α) (ha : a.closed = false) (hb : b.closed = true)
    (mesh : OpenMeetMerge.Mesh a.rows b.rows (a.labels ++ b.labels))
    (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent (.inter ((a.den e).value ls) ((b.den e).value ls))
      (((makeLayout a b mesh).env e).value ls) := by
  rw [a.value,b.value,ha,hb]
  let p := a.payload e ls
  let q := b.payload e ls
  have left := WidthRaw.concrete_view false p
  have right := WidthRaw.concrete_view true q
  rw [a.labels_payload] at left
  rw [b.labels_payload] at right
  let m := a.labels ++ b.labels
  let c := b.labels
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
  have middle := MixedSplit.concrete_exact a.labels b.labels (lookup .top p) (lookup .top q)
  have same := ClosedSplit.payload_change m c (MixedSplit.sub a.labels b.labels) _ _ h
  change Common.Equivalent (.inter (WidthRaw.concrete false p) (WidthRaw.concrete true q))
    (SplitChannels.concrete (fun l => ((lookup fallback mesh.rows l).den e).value ls) m c)
  rw [same]
  exact Common.equivalent_trans
    ⟨Common.common_inter_mono left.1 right.1,Common.common_inter_mono left.2 right.2⟩ middle

def merge (a b : WidthPiece.Source n α) :
    Option {s : Source n α // s.code = .inter a.code b.code} :=
  if ha : a.normal.closed = false then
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

private theorem inter_comm (x y : Ty) : Common.Equivalent (.inter x y) (.inter y x) := by
  have a := (Common.common_inter_is_meet x y (.inter x y)).mp (Common.subtype_refl _)
  have b := (Common.common_inter_is_meet y x (.inter y x)).mp (Common.subtype_refl _)
  exact ⟨(Common.common_inter_is_meet y x _).mpr ⟨a.2,a.1⟩,
    (Common.common_inter_is_meet x y _).mpr ⟨b.2,b.1⟩⟩

def either (a b : WidthPiece.Source n α) :
    Option {s : Source n α // s.code = .inter a.code b.code} :=
  (merge a b).orElse fun _ => do
    let z ← merge b a
    let q : Source n α := {
      code := .inter a.code b.code
      normal := z.val.normal
      view e ls := by
        have h := z.val.view e ls
        rw [z.property] at h
        exact Common.equivalent_trans (inter_comm _ _) h
    }
    some ⟨q,rfl⟩

end Yulang.I143.C684.MixedPiece
