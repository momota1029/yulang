import Fresh.MonoCostBound

/-! Bound the final table separately from the temporary work.
    Instructions here count occurrences of `Instr` in live entries.
    This does not assign a fixed byte size to arbitrary integers. -/
namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

def Code.instructions : Code → Nat
  | .one _ => 1
  | .ifZero _ _ => 2

def instructions : Table → Nat
  | .empty => 0
  | .node c l r => (c.map Code.instructions).getD 0 + instructions l + instructions r

namespace Cost

theorem instructions_write (t : Table) (i : Nat) (x : Code) :
    instructions (t.write i x) ≤ instructions t + 2 := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    have old : instructions t =
        (t.value.map Code.instructions).getD 0 + instructions t.left + instructions t.right := by
      cases t <;> rfl
    cases i with
    | zero =>
      have cap : x.instructions ≤ 2 := by cases x <;> simp [Code.instructions]
      rw [Index.write,instructions,Option.map_some,Option.getD_some,old]
      omega
    | succ i =>
      have step := ih (i/2) (Nat.lt_succ_of_le (Nat.div_le_self _ _))
      rw [Index.write,old]
      split
      · have h := step t.left
        rw [instructions]
        omega
      · have h := step t.right
        rw [instructions]
        omega

theorem emit_growth (t : Index Draft) (out : Table) (i : Nat) :
    instructions (emit t out i) ≤ instructions out + 2 ∧
    (emit t out i).nodes ≤ out.nodes + Index.height i := by
  rw [emit]
  split
  · exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  · exact ⟨instructions_write ..,Index.nodes_write_le ..⟩

theorem table_growth (t : Index Draft) (out : Table) (names : List Nat) :
    instructions (names.foldl (emit t) out) ≤ instructions out + 2 * names.length ∧
    (names.foldl (emit t) out).nodes ≤ out.nodes + (names.map Index.height).sum := by
  induction names generalizing out with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons,List.length_cons,List.map_cons,List.sum_cons]
    obtain ⟨ic,nc⟩ := emit_growth t out i
    obtain ⟨ip,np⟩ := ih (emit t out i)
    constructor <;> omega

end Cost

theorem code_size (ds : Definitions) (plan : Scc.Plan) :
    instructions (assemble ds plan) ≤ 2 * ds.names.length ∧
      (assemble ds plan).nodes ≤ (ds.names.map Index.height).sum := by
  have h := Cost.table_growth
    (plan.foldl patch (ds.names.foldl (install ds) .empty)) .empty ds.names
  rw [instructions,Index.nodes,Nat.zero_add,Nat.zero_add] at h
  exact h

end Fresh.Mono
