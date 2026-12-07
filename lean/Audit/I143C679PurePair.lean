import Yulang.I143PurePairTrial679

namespace Yulang.I143.C679.ActualPurePair
open Yulang.I142.C677 (Input infer Declarative)
open Yulang.I141.C675 (Resolved)
open CommonEffectRequestGeneration (Computation Declaration)

private def choose : Declaration Empty :=
  ⟨2,31,[],.pair (.var (.inr 0)) (.var (.inr 1)),.var (.inr 0)⟩

def source (body : Resolved 1) : Input 1 :=
  ⟨[choose], [⟨.base .int,[71]⟩],
    .handler .all 0 (.request 0 (.pair (.lit .bool) (.lit .bool))) (.var 0) body⟩

def pair : Resolved 1 := .pair (.var 0) (.var 1)
def first : Input 1 := source (.letE pair (.fst (.var 0)))
def repeated : Input 1 := source (.letE pair (.pair (.var 0) (.var 0)))
def reverse : Input 1 := source (.letE pair (.pair (.snd (.var 0)) (.fst (.var 0))))
def effectful : Input 1 := source (.letE (.var 2) (.pair (.var 0) (.var 0)))
def differentScope : Input 1 := source (.letE pair (.lam (.var 0)))
def captured : Input 1 := source (.letE pair (.pair (.var 0) (.var 3)))

#guard (infer first).residual.isSome
#guard (MultiRigidTrial.resume first).residual.isSome
#guard (PurePairTrial.resume first).alternatives.length == 1
#guard (PurePairTrial.resume repeated).alternatives.length == 1
#guard (PurePairTrial.resume reverse).alternatives.length == 1
#guard !(PurePairTrial.resume first).residual.isSome
#guard !(PurePairTrial.resume repeated).residual.isSome
#guard !(PurePairTrial.resume reverse).residual.isSome
#guard !(PurePairTrial.eligible effectful)
#guard !(PurePairTrial.eligible differentScope)
#guard (PurePairTrial.resume captured).alternatives.length == 1
#guard !(PurePairTrial.resume captured).residual.isSome

theorem leaves_effectful : PurePairLet.input effectful = effectful := rfl
theorem leaves_nested_binder : PurePairLet.input differentScope = differentScope := rfl

theorem first_exact (out : Computation) :
    Declarative (source (.fst pair)) out ↔ Declarative first out :=
  PurePairLet.input_exact first out
theorem repeated_exact (out : Computation) :
    Declarative (source (.pair pair pair)) out ↔ Declarative repeated out :=
  PurePairLet.input_exact repeated out
theorem reverse_exact (out : Computation) :
    Declarative (source (.pair (.snd pair) (.fst pair))) out ↔ Declarative reverse out :=
  PurePairLet.input_exact reverse out

theorem capture_exact (out : Computation) :
    Declarative (source (.pair pair (.var 2))) out ↔ Declarative captured out :=
  PurePairLet.input_exact captured out

open CommonEffectRecursiveSource (Typing)
open Yulang.I142.C677 (declaredContext declaredSignatures External)

private def capturedRow : Common.Row := (CommonSignedRows.commonAlgebra 1).head 71

/-- The external computation was at 3 in the let body and at 2 after
removing that binder. The nonempty action row is required in every
independent typing, not just in a returned sample. -/
theorem captured_effect_required (out : Computation) (typed : Declarative captured out) :
    Common.rowLe capturedRow out.2 := by
  let i := source (.pair pair (.var 2))
  have h := (capture_exact out).mpr typed
  change Typing (declaredSignatures i) (declaredContext i)
    (.handler .all 0 (.request 0 (.pair (.lit .bool) (.lit .bool))) (.var 0)
      (.pair (.pair (.var 0) (.var 1)) (.var 2))) out at h
  obtain ⟨sig,_,_,_,_,_,_,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
  obtain ⟨op,opTyped,_,rows⟩ := arms (fun _ => .base .bool)
  obtain ⟨_,a,_,hvar,up⟩ := (Typing.pair_iff _ _ _ _ _).mp opTyped
  have hrow : Common.rowLe (External.eval 1 ⟨.base .int,[71]⟩).2 a.2 :=
    ((PurePairLet.mono_var (i := 2) (v := External.eval 1 ⟨.base .int,[71]⟩) rfl).mp hvar).2
  intro o he
  apply rows o
  exact Or.inr (Or.inr (up.2 o (Or.inr (hrow o (Or.inl he)))))

end Yulang.I143.C679.ActualPurePair

#print axioms Yulang.I143.C679.PurePairLet.Uses.mapTyping
#print axioms Yulang.I143.C679.PurePairLet.pure_pair_least
#print axioms Yulang.I143.C679.PurePairLet.inline_exact
#print axioms Yulang.I143.C679.PurePairLet.arm_exact
#print axioms Yulang.I143.C679.PurePairLet.input_exact
#print axioms Yulang.I143.C679.PurePairTrial.resume_sound
#print axioms Yulang.I143.C679.PurePairTrial.pending_exact
#print axioms Yulang.I143.C679.PurePairTrial.checked_readback
#print axioms Yulang.I143.C679.ActualPurePair.leaves_effectful
#print axioms Yulang.I143.C679.ActualPurePair.leaves_nested_binder
#print axioms Yulang.I143.C679.ActualPurePair.first_exact
#print axioms Yulang.I143.C679.ActualPurePair.repeated_exact
#print axioms Yulang.I143.C679.ActualPurePair.reverse_exact

#print axioms Yulang.I143.C679.ActualPurePair.capture_exact
#print axioms Yulang.I143.C679.ActualPurePair.captured_effect_required
