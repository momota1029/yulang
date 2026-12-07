import Yulang.I143NegativeTransfer687

/-! The executable check scans the authored term and only certifies
a local when every negative use is an entire arrow domain. -/
namespace Yulang.I143.C687.NegativeDecoder
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm CompTerm)
open C679.DenseClauses (tyNames)
open C684.UniversalPiece (Piece)
open IndependentResult (write write_self write_away)
open MixedCellDecoder (apart stable)
open NegativeTemplate (Shape Domain fill)

variable {n : Nat} {α : Type}

abbrev Term := TyTerm (α ⊕ Fin n)

structure Cover (j : Fin n) (t : Term (n := n) (α := α)) where
  body : (α → Computation) → (Fin n → Ty) → Shape
  reads : ∀ e ls A, t.eval Common.model (localEnv e (write ls j A)) = fill A (body e ls)

structure Argument (j : Fin n) (t : Term (n := n) (α := α)) where
  shape : (α → Computation) → (Fin n → Ty) → Domain
  reads : ∀ e ls A, t.eval Common.model (localEnv e (write ls j A)) = (shape e ls).fill A

def constant (j : Fin n) (t : Term (n := n) (α := α)) (absence : (tyNames t).all (apart j) = true) :
    Cover j t :=
  ⟨fun e ls => .fixed (t.eval Common.model (localEnv e ls)),stable j t absence⟩

def fixedArg (j : Fin n) (t : Term (n := n) (α := α)) : Option (Argument j t) :=
  if no : (tyNames t).all (apart j) = true then
    some ⟨fun e ls => .fixed (t.eval Common.model (localEnv e ls)),stable j t no⟩
  else none

def argument (j : Fin n) : (t : Term (n := n) (α := α)) → Option (Argument j t)
  | .var (.inr k) =>
    if same : k = j then
      some ⟨fun _ _ => .slot,by intros; subst k; exact write_self _ _ _⟩
    else fixedArg j (.var (.inr k))
  | t => fixedArg j t

theorem rows_unchanged (j : Fin n) (r : RowTerm (α ⊕ Fin n)) (e : α → Computation) (ls : Fin n → Ty) (A : Ty) :
    r.eval Common.model (localEnv e (write ls j A)) = r.eval Common.model (localEnv e ls) := by
  induction r with
  | empty => rfl
  | var k => cases k <;> rfl
  | join l r ihL ihR => simp only [RowTerm.eval,ihL,ihR]

def scan (j : Fin n) : (t : Term (n := n) (α := α)) → Option (Cover j t)
  | .union a b => do
    let p ← scan j a
    let q ← scan j b
    some ⟨fun e ls => .union (p.body e ls) (q.body e ls),by
      intro e ls A; simp only [TyTerm.eval,p.reads,q.reads,fill]; rfl⟩
  | .inter a b => do
    let p ← scan j a
    let q ← scan j b
    some ⟨fun e ls => .inter (p.body e ls) (q.body e ls),by
      intro e ls A; simp only [TyTerm.eval,p.reads,q.reads,fill]; rfl⟩
  | .pair a b => do
    let p ← scan j a
    let q ← scan j b
    some ⟨fun e ls => .pair (p.body e ls) (q.body e ls),by
      intro e ls A; simp only [TyTerm.eval,p.reads,q.reads,fill]; rfl⟩
  | .variant k a => do
    let p ← scan j a
    some ⟨fun e ls => .variant k (p.body e ls),by
      intro e ls A; simp only [TyTerm.eval,p.reads,fill]; rfl⟩
  | .required k a => do
    let p ← scan j a
    some ⟨fun e ls => .record k (p.body e ls) (.fixed .emptyRecord),by
      intro e ls A; simp only [TyTerm.eval,p.reads,fill]; rfl⟩
  | .record k a b => do
    let p ← scan j a
    let q ← scan j b
    some ⟨fun e ls => .record k (p.body e ls) (q.body e ls),by
      intro e ls A; simp only [TyTerm.eval,p.reads,q.reads,fill]; rfl⟩
  | .arrow a ri b ro => do
    let p ← argument j a
    let q ← scan j b
    some ⟨fun e ls => .arrow (p.shape e ls) (ri.eval Common.model (localEnv e ls))
      (ro.eval Common.model (localEnv e ls)) (q.body e ls),by
      intro e ls A
      simp only [TyTerm.eval,p.reads,q.reads,rows_unchanged,fill]
      rfl⟩
  | t =>
    if no : (tyNames t).all (apart j) = true then
      some (constant j t no)
    else none
termination_by structural t => t

def substitute (j : Fin n) : α ⊕ Fin n → CompTerm (α ⊕ Fin n)
  | .inl a => .var (.inl a)
  | .inr k => if k = j then .pure .bottom else .var (.inr k)

theorem substituting (j : Fin n) (e : α → Computation) (ls : Fin n → Ty) :
    (fun x => (substitute j x).eval Common.model (localEnv e ls)) = localEnv e (write ls j .bottom) := by
  funext k
  cases k with
  | inl a => rfl
  | inr k =>
    by_cases same : k = j
    · subst k
      simp [substitute,localEnv,write,CompTerm.eval,CompTerm.pure,TyTerm.eval,RowTerm.eval]
      rfl
    · simp [substitute,same,localEnv,write,CompTerm.eval,CompTerm.var,TyTerm.eval,RowTerm.eval]

theorem replaced (j : Fin n) (t : Term (n := n) (α := α)) (e : α → Computation) (ls : Fin n → Ty) :
    (t.subst (substitute j)).eval Common.model (localEnv e ls) =
      t.eval Common.model (localEnv e (write ls j .bottom)) := by
  rw [TyTerm.eval_subst,substituting]

def piece (j : Fin n) (t : Term (n := n) (α := α)) (S : Cover j t)
    (B : Piece n α) (known : B.term = t.subst (substitute j)) : Piece n α where
  term := .inter (.var (.inr j)) t
  pol flag := if flag then B.pol true else .bottom
  den e := NegativeTransfer.envelope j (fun ls => t.eval Common.model (localEnv e ls)) (S.body e)
    (B.den e) (S.reads e) (by
      intro ls
      rw [← B.interp,known,replaced,S.reads])
  interp _ _ := rfl
  low _ := rfl
  hi e := by simp only [ite_true,B.hi]; rfl

def direct (t : Term (n := n) (α := α)) : Option {p : Piece n α // p.term = t} :=
  match t with
  | .inter (.var (.inr j)) rest => do
    let s ← scan j rest
    let b ← RepeatedSpineDecoder.decode (rest.subst (substitute j))
    pure ⟨piece j rest s b.val b.property,rfl⟩
  | _ => none

def decode (t : Term (n := n) (α := α)) : Option {p : Piece n α // p.term = t} :=
  (RepeatedSpineDecoder.decode t).orElse fun _ =>
    (direct t).orElse fun _ => match t with
    | .inter a b => TopCellDecoder.reverseWith direct a b
    | _ => none

end Yulang.I143.C687.NegativeDecoder

namespace Yulang.I143.C687.NegativeResume
def entry : C683.Pipeline.Entry := CertifiedCellResume.entry LiteralCallReject.entry NegativeDecoder.decode
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @CertifiedCellResume.check LiteralCallReject.entry NegativeDecoder.decode s
abbrev readback {s : Nat} := @CertifiedCellResume.readback LiteralCallReject.entry NegativeDecoder.decode s
end Yulang.I143.C687.NegativeResume
