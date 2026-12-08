import Yulang.I146SharedCallbackActualResidualC701

/-! Two independently resolved numeric operation sites can implement
the same symbolic send, with no test on ground valuation equality.
The coded output is recovered from the existing visitor, not supplied
to it as a source field. -/
namespace Yulang.I146.C701.Send

open Core.PresenceGeneration (Comp CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C687
open Yulang.I144.C690.Interface (Typed)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I145.C697
open Yulang.I145.C697.Emitter (Step Ty Code Row Need centerName localName visit)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Common (rowEmpty rowLe_refl subtype_refl)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

structure Sites (table : List (SymbolicCenter.Ref n)) where
  request : Nat
  handler : Nat
  ref : SymbolicCenter.Ref n
  sends : table[request]? = some ref
  handles : table[handler]? = some ref

def Sites.input (p : Sites table) : SymbolicEntry.Input n :=
  ⟨table,SymbolicEntry.author ⟨p.request,p.handler⟩⟩

theorem independent_send_minimum (p : Sites table) (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) p.input) v out ↔
      Comp.le Common.model (FixedSend.minimum p.ref.declaration (v p.ref.center)) out := by
  exact TwoIndexSend.lambda_exact _ _ _ _ _ (SymbolicTyping.declarations_found _ _ _ _ p.sends)
    (SymbolicTyping.declarations_found _ _ _ _ p.handles) _

def center (p : Sites table) : Ty n := .var (centerName p.ref.center)

def outputRow (p : Sites table) : Row n := .var (.operation p.ref.declaration)

def shape (p : Sites table) (slot : Nat) : Code n :=
  .pure (.arrow (.inter (.var (localName slot)) (center p)) .empty (center p) (outputRow p))

def visited (p : Sites table) : Step n :=
  ⟨shape p 0,[],some ⟨localName 0,[center p],true,⟨center p,outputRow p⟩⟩⟩

set_option maxHeartbeats 2000000 in
theorem actual_linear_send_visit (p : Sites table) :
    visit table [] p.input.ast 0 = some (visited p,1) := by
  obtain ⟨r,h,d,sends,handles⟩ := p
  simp [Sites.input,SymbolicEntry.author,visit,Emitter.request,Emitter.handler,Emitter.lookup,sends,handles,
    Emitter.use,Emitter.Step.pure,CompTerm.pure,Emitter.apply,Emitter.makeLambda,Emitter.collect,
    Emitter.join,Emitter.merge,Emitter.meet,Emitter.eqTy,Emitter.eqRow,Emitter.sameBase,
    Emitter.Need.trivial,Emitter.select,Named.minus,shape,center,outputRow,localName,centerName,CompTerm.var,
    CommonEffectRequestGeneration.Permission.allows,bind,Option.pure_def,visited,
    Emitter.Need.names,Yulang.I145.C696.Readback.typeSlots,Yulang.I145.C696.Readback.rowSlots,
    CompTerm.subst,TyTerm.subst,RowTerm.subst]

end Yulang.I146.C701.Send
