import Yulang.I143AlignedUnion683

/-! Union fields with identical structural frames only. The two sides
may use different actual local indices, never a guessed captured slot. -/
namespace Yulang.I143.C683.UnionFrame

open Yulang.I143.C682
open Common (Ty Subtype rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm RowTerm)
open ModularEnvelope (Envelope template)
open SpinePiece (Piece)

inductive Frame (n : Nat) where
  | hole : Fin n → Fin n → Frame n
  | fn : Frame n → Frame n → Frame n
  | pair : Frame n → Frame n → Frame n
  | variant : Nat → Frame n → Frame n
  | scalar : Inference.Base → Frame n
  | top
  | bottom
  | width
  | exactEmpty

variable {n : Nat} {α : Type}

def Frame.shape (side : Bool) : Frame n → NestedRewrite.Shape n α
  | .hole i j => .hole (if side then j else i)
  | .fn a b => .fn (a.shape side) .empty (b.shape side) .empty
  | .pair a b => .pair (a.shape side) (b.shape side)
  | .variant l a => .variant l (a.shape side)
  | .scalar b => .fixed (.base b)
  | .top => .fixed .top
  | .bottom => .fixed .bottom
  | .width => .fixed .emptyRecord
  | .exactEmpty => .fixed .exactEmpty

theorem Frame.pol_same (p : Frame n) (pol : Bool) :
    ((p.shape false : NestedRewrite.Shape n α).extreme pol) =
      (p.shape true).extreme pol := by
  induction p generalizing pol <;> cases pol <;> simp_all [Frame.shape,NestedRewrite.Shape.extreme]

theorem Frame.diagonal (p : Frame n) (e : α → Computation) (x : Ty) :
    NestedEnvelope.eval (fun _ => x) ((p.shape false).denote e) =
      NestedEnvelope.eval (fun _ => x) ((p.shape true).denote e) := by
  induction p <;> simp_all [Frame.shape,NestedRewrite.Shape.denote,NestedEnvelope.eval] <;> rfl

private theorem trans_at {r : Nat} {a b c : T}
    (ab : ProducerLeAt rowLe r a b) (bc : ProducerLeAt rowLe r b c) : ProducerLeAt rowLe r a c :=
  (producerLeAt_iff_probe _ _ _).mpr (fun e o h =>
    (producerLeAt_iff_probe _ _ _).mp ab e o ((producerLeAt_iff_probe _ _ _).mp bc e o h))

def Frame.env (p : Frame n) (e : α → Computation) : Envelope (Fin n) :=
  let a := template ((p.shape false).denote e)
  let b := template ((p.shape true).denote e)
  {
    value ls := .union (a.value ls) (b.value ls)
    lower := a.lower
    upper := a.upper
    brackets ls := by
      have up : a.upper = b.upper := by
        change NestedEnvelope.extreme true ((p.shape false).denote e) =
          NestedEnvelope.extreme true ((p.shape true).denote e)
        rw [← NestedRewrite.Shape.extreme_exact,← NestedRewrite.Shape.extreme_exact]
        rw [p.pol_same]
      have leftBelow :
          Subtype (a.value ls) (.union (a.value ls) (b.value ls)) :=
        ((Common.common_union_is_join _ _ _).mp (Common.subtype_refl _)).1
      exact ⟨Common.subtype_trans (a.brackets ls).1 leftBelow,
        (Common.common_union_is_join _ _ _).mpr ⟨(a.brackets ls).2,up ▸ (b.brackets ls).2⟩⟩
    transfer d r Q k fresh := by
      let x := C679.NoFiniteProbes.tagged k
      let ls : Fin n → Ty := fun _ => x
      have same : a.value ls = b.value ls := p.diagonal e x
      have eq : Common.Equivalent (.union (a.value ls) (b.value ls)) (a.value ls) := by
        rw [← same]; exact AlignedUnion.collapse _
      exact ⟨fun h => (a.transfer d r Q k fresh).1 (trans_at h (eq.1 d r)),
        fun h => (a.transfer d r Q k fresh).2 (trans_at (eq.2 d r) h)⟩
  }

def Frame.piece (p : Frame n) : Piece n α where
  term := .union (p.shape false).encode (p.shape true).encode
  pol k := (p.shape false).extreme k
  den e := p.env e
  learned := true
  interp e ls := by
    simp only [TyTerm.eval,NestedRewrite.Shape.encode_exact,Frame.env,template]
    rfl
  low e := (p.shape false).extreme_exact e false
  hi e := (p.shape false).extreme_exact e true

def matchTerms : (a b : TyTerm (α ⊕ Fin n)) →
    Option {f : Frame n // (f.shape false).encode = a ∧ (f.shape true).encode = b}
  | .var (.inr i), .var (.inr j) => some ⟨.hole i j, rfl, rfl⟩
  | .arrow a .empty b .empty, .arrow c .empty d .empty => do
    let ac ← matchTerms a c
    let bd ← matchTerms b d
    some ⟨.fn ac.val bd.val,by
      simp only [Frame.shape,NestedRewrite.Shape.encode,RowTerm.rename,ac.property.1,ac.property.2,bd.property.1,bd.property.2, and_self]⟩
  | .pair a b, .pair c d => do
    let ac ← matchTerms a c
    let bd ← matchTerms b d
    some ⟨.pair ac.val bd.val,by
      simp only [Frame.shape,NestedRewrite.Shape.encode,ac.property.1,ac.property.2,bd.property.1,bd.property.2,and_self]⟩
  | .variant l a, .variant k b =>
    if same : l = k then do
      let ab ← matchTerms a b
      some ⟨.variant l ab.val,by
        simp only [Frame.shape,NestedRewrite.Shape.encode,ab.property.1,ab.property.2,same,and_self]⟩
    else none
  | .base b, .base c => if same : b = c then some ⟨.scalar b,rfl,by subst c; rfl⟩ else none
  | .top,.top => some ⟨.top,rfl,rfl⟩
  | .bottom,.bottom => some ⟨.bottom,rfl,rfl⟩
  | .emptyRecord,.emptyRecord => some ⟨.width,rfl,rfl⟩
  | .exactEmpty,.exactEmpty => some ⟨.exactEmpty,rfl,rfl⟩
  | _,_ => none
termination_by structural a => a

def merge (p q : Piece n α) : Option {r : Piece n α // r.term = .union p.term q.term} :=
  (matchTerms p.term q.term).map fun f => ⟨f.val.piece,by
    simp only [Frame.piece,f.property.1,f.property.2]⟩

end Yulang.I143.C683.UnionFrame
