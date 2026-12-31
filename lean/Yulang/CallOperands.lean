import Yulang.RegisterCalls

/-!
The argument list records local reads in execution order. A backward
liveness pass can conservatively retain more locals than the continuation
needs. Prior captures and the saved callee are already separate values.
-/
namespace Yulang.CallOperands

variable {α : Type}

/-- Return the list of actuals followed by the remaining register file.
The predicate may exclude any slot, including the environment at zero. -/
def gather (allowed : Nat → Bool) (live : List Nat) (empty : α) :
    List Nat → List α → List (Option α) × List α
  | [], regs => ([], regs)
  | i :: rest, regs =>
    let next := if allowed i = true ∧ i ∉ rest ∧ i ∉ live then regs.set i empty else regs
    let result := gather allowed live empty rest next
    (regs[i]? :: result.1, result.2)

/-- Even with duplicates, every actual equals the original read, and
every retained register still has its original value at the return site. -/
theorem snapshot (allowed : Nat → Bool) (live : List Nat) (empty : α)
    (args : List Nat) (regs : List α) :
    (gather allowed live empty args regs).1 = args.map (fun i => regs[i]?) ∧
    ∀ i ∈ live, (gather allowed live empty args regs).2[i]? = regs[i]? := by
  induction args generalizing regs with
  | nil => simp [gather]
  | cons i rest ih =>
    simp only [gather, List.map_cons]
    split
    · next h =>
        obtain ⟨_, later, kept⟩ := h
        obtain ⟨actuals, remaining⟩ := ih (regs.set i empty)
        constructor
        · rw [actuals]
          congr 1
          apply List.map_congr_left
          intro j use
          exact RegisterCalls.consume regs i j empty (by rintro rfl; contradiction)
        · intro j use
          rw [remaining j use]
          exact RegisterCalls.consume regs i j empty (by rintro rfl; contradiction)
    · exact ⟨congrArg (List.cons regs[i]?) (ih regs).1, (ih regs).2⟩

end Yulang.CallOperands
