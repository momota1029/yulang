import Yulang.GeneralDeclarativeI65I74SurfaceS1Emitter574
import Yulang.GeneralDeclarativeI65I74SurfaceS1Canonical573

set_option maxHeartbeats 4000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574

def hasActualCall (f : File) (q : Nat) : Bool :=
  match atStmt f q with
  | some (.invocation _) => true
  | _ => false

theorem has_actual_call_exact (f : File) (q : Nat) :
    hasActualCall f q = true ↔ ∃ c, CallAt f q c := by
  cases h : atStmt f q with
  | none => simp [hasActualCall,CallAt,h]
  | some s => cases s <;> simp [hasActualCall,CallAt,h]

/-- Recomputing canonical source data is a decision procedure for a
candidate tape, not a decision of body typing, selection, or K2. -/
def checkSourceTape (f : File) (q : Nat) (t : Tape) : Bool :=
  decide (SyntaxScope f) && hasActualCall f q && decide (t = emittedTape f q)

/-- This uses the independent frozen ExactTape relation on the RHS.
The checker also fails for an out-of-scope file or a non-call address. -/
theorem check_source_tape_exact (f : File) (q : Nat) (t : Tape) :
    checkSourceTape f q t = true ↔
      ∃ c, SyntaxScope f ∧ CallAt f q c ∧ ExactTape f q c t := by
  simp only [checkSourceTape,Bool.and_eq_true_iff,decide_eq_true_eq,has_actual_call_exact]
  constructor
  · rintro ⟨⟨sc,c,call⟩,same⟩
    rw [same]
    exact ⟨c,sc,call,executable_tape_has_every_original_field sc call⟩
  · rintro ⟨c,sc,call,exactness⟩
    exact ⟨⟨sc,c,call⟩,Canonical573.exact_tape_unique exactness
      (executable_tape_has_every_original_field sc call)⟩

theorem check_source_tape_rejects {f : File} {q : Nat} {t : Tape}
    (no : ∀ c, CallAt f q c → ¬ ExactTape f q c t) :
    checkSourceTape f q t = false := by
  cases h : checkSourceTape f q t with
  | false => rfl
  | true =>
    obtain ⟨c,_,call,tape⟩ := (check_source_tape_exact f q t).1 h
    exact False.elim (no c call tape)

/-- At a known call argument, the reference payload is uniquely at
that statement lookup. Equality of the returned tape is not a premise. -/
theorem has_actual_call_payload_unique {f : File} {q : Nat} {c d : Call}
    (hc : CallAt f q c) (hd : CallAt f q d) : c = d := by
  have both : some (Statement.invocation c) = some (.invocation d) := hc.symm.trans hd
  exact Statement.invocation.inj (Option.some.inj both)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574
