import Yulang.I144FragmentC690

namespace Yulang.I145.C696
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I144
open Yulang.I144.C690.Fragment (Program)
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Declaration Declarations)

structure Signs where
  pos : Bool
  neg : Bool
  deriving DecidableEq, Repr

def Signs.zero : Signs := ⟨false,false⟩
def Signs.plus : Signs := ⟨true,false⟩
def Signs.flip (x : Signs) : Signs := ⟨x.neg,x.pos⟩
def Signs.join (x y : Signs) : Signs := ⟨x.pos || y.pos,x.neg || y.neg⟩
def Signs.oneSided (x : Signs) : Bool := !(x.pos && x.neg)

def writtenSigns (localId : Fin n) : TyTerm (Empty ⊕ Fin n) → Signs
  | .var (.inl e) => e.elim
  | .var (.inr j) => if j = localId then .plus else .zero
  | .pair a b | .record _ a b | .union a b | .inter a b | .recordDefault _ a b =>
    (writtenSigns localId a).join (writtenSigns localId b)
  | .variant _ a | .required _ a => writtenSigns localId a
  | .arrow a _ b _ => (writtenSigns localId a).flip.join (writtenSigns localId b)
  | _ => .zero

structure Uses where
  payload : Bool
  resume : Bool
  relay : Bool
  deriving DecidableEq, Repr

def Uses.none : Uses := ⟨false,false,false⟩
def Uses.join (x y : Uses) : Uses :=
  ⟨x.payload || y.payload,x.resume || y.resume,x.relay || y.relay⟩

def boundUses (pay res : Nat) : Resolved s → Uses
  | .var j => ⟨j == pay,j == res,false⟩
  | .app (.var j) (.var k) =>
    if j == res && k == pay then ⟨false,false,true⟩
    else ⟨j == pay || k == pay,j == res || k == res,false⟩
  | .app a b | .pair a b | .record _ a b => (boundUses pay res a).join (boundUses pay res b)
  | .branch g a b => ((boundUses pay res g).join (boundUses pay res a)).join (boundUses pay res b)
  | .lam b => boundUses (pay+1) (res+1) b
  | .letE a b => (boundUses pay res a).join (boundUses (pay+1) (res+1) b)
  | .handler _ _ a b c =>
    ((boundUses pay res a).join (boundUses (pay+1) (res+1) b)).join
      (boundUses (pay+2) (res+2) c)
  | .fst a | .snd a | .field _ a | .variant _ a | .request _ a | .boundary _ a =>
    boundUses pay res a
  | .lit _ | .emptyRecord => .none

def allowedLocal (d : Declaration Empty) (u : Uses) (j : Fin d.locals) : Bool :=
  let input := writtenSigns j d.input
  let output := writtenSigns j d.output
  let openFlow := (if u.payload then input else .zero).join (if u.resume then output.flip else .zero)
  let transfer := input.join output
  openFlow.oneSided && (!u.relay || transfer.oneSided)

def allowedArm (d : Declaration Empty) (c : Resolved s) : Bool :=
  let u := boundUses 0 1 c
  (List.finRange d.locals).all (allowedLocal d u)

def localSyntax (ds : Declarations Empty) : Resolved s → Bool
  | .var _ | .lit _ | .emptyRecord => true
  | .lam a | .fst a | .snd a | .field _ a | .variant _ a | .request _ a | .boundary _ a =>
    localSyntax ds a
  | .app a b | .pair a b | .record _ a b | .letE a b => localSyntax ds a && localSyntax ds b
  | .branch a b c => localSyntax ds a && localSyntax ds b && localSyntax ds c
  | .handler _ op a b c =>
    ((ds[op]?).any (fun d => allowedArm d c)) &&
      localSyntax ds a && localSyntax ds b && localSyntax ds c

def proposed : Program s n → Bool
  | .ground i => C690.Fragment.ground i && localSyntax i.declarations i.body
  | .family z => C690.Fragment.family z

def ProposedF (i : Program s n) : Prop := proposed i = true

instance (i : Program s n) : Decidable (ProposedF i) :=
  inferInstanceAs (Decidable (proposed i = true))

theorem contained {i : Program s n} (h : ProposedF i) : C690.Fragment.F i := by
  cases i with
  | ground i => exact (Bool.and_eq_true_iff.mp h).1
  | family _ => exact h

theorem family_unchanged (i : Yulang.I143.C689.SymbolicEntry.Input n) :
    ProposedF (Program.family (s := s) i) ↔ C690.Fragment.F (Program.family (s := s) i) :=
  Iff.rfl

theorem unused (d : Declaration Empty) (u : Uses) (h : u = .none) (j : Fin d.locals) :
    allowedLocal d u j = true := by
  subst u
  simp [allowedLocal,Uses.none,Signs.zero,Signs.join,Signs.oneSided]

end Yulang.I145.C696
