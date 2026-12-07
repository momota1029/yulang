import Yulang.I143UnionFrame683

/-! Intersect fields with identical structural frames only. The two sides
may use different actual local indices, never a guessed captured slot. -/
namespace Yulang.I143.C683.InterFrame

open Yulang.I143.C682
open Common (Ty Subtype rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm RowTerm)
open ModularEnvelope (Envelope template)
open SpinePiece (Piece)

open UnionFrame (Frame)

variable {n : Nat} {α : Type}

private theorem trans_at {r : Nat} {a b c : T}
    (ab : ProducerLeAt rowLe r a b) (bc : ProducerLeAt rowLe r b c) : ProducerLeAt rowLe r a c :=
  (producerLeAt_iff_probe _ _ _).mpr (fun e o h =>
    (producerLeAt_iff_probe _ _ _).mp ab e o ((producerLeAt_iff_probe _ _ _).mp bc e o h))

def Frame.env (p : Frame n) (e : α → Computation) : Envelope (Fin n) :=
  let a := template ((p.shape false).denote e)
  let b := template ((p.shape true).denote e)
  {
    value ls := .inter (a.value ls) (b.value ls)
    lower := a.lower
    upper := a.upper
    brackets ls := by
      have lo : a.lower = b.lower := by
        change NestedEnvelope.extreme false ((p.shape false).denote e) =
          NestedEnvelope.extreme false ((p.shape true).denote e)
        rw [← NestedRewrite.Shape.extreme_exact,← NestedRewrite.Shape.extreme_exact,p.pol_same]
      have below : Subtype (.inter (a.value ls) (b.value ls)) (a.value ls) :=
        ((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).1
      exact ⟨(Common.common_inter_is_meet _ _ _).mpr ⟨(a.brackets ls).1,lo ▸ (b.brackets ls).1⟩,
        Common.subtype_trans below (a.brackets ls).2⟩
    transfer d r Q k fresh := by
      let x := C679.NoFiniteProbes.tagged k
      let ls : Fin n → Ty := fun _ => x
      have same : a.value ls = b.value ls := p.diagonal e x
      have eq : Common.Equivalent (.inter (a.value ls) (b.value ls)) (a.value ls) := by
        rw [← same]
        exact ⟨((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).1,
          (Common.common_inter_is_meet _ _ _).mpr ⟨Common.subtype_refl _,Common.subtype_refl _⟩⟩
      exact ⟨fun h => (a.transfer d r Q k fresh).1 (trans_at h (eq.1 d r)),
        fun h => (a.transfer d r Q k fresh).2 (trans_at (eq.2 d r) h)⟩
  }

def Frame.piece (p : Frame n) : Piece n α where
  term := .inter (p.shape false).encode (p.shape true).encode
  pol k := (p.shape false).extreme k
  den e := Frame.env p e
  learned := true
  interp e ls := by
    simp only [TyTerm.eval,NestedRewrite.Shape.encode_exact,Frame.env,template]
    rfl
  low e := (p.shape false).extreme_exact e false
  hi e := (p.shape false).extreme_exact e true

def merge (p q : Piece n α) : Option {r : Piece n α // r.term = .inter p.term q.term} :=
  (UnionFrame.matchTerms p.term q.term).map fun f => ⟨Frame.piece f.val,by
    simp only [Frame.piece,f.property.1,f.property.2]⟩

end Yulang.I143.C683.InterFrame
