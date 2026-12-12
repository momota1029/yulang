import Fresh.IntervalPairPathCost

/-! A linear system forces exponentially many leaves in every
    unfolded witness. It still admits sharing and indexed observations. -/
namespace Fresh.Interval.Rigid.Pair
open Refine

def copies : Nat → Constraints
  | 0 => [(.hole 0,.any),(.any,.hole 0)]
  | n+1 =>
    let t := I.arr (.hole n) (.hole n)
    (.hole (n+1),t) :: (t,.hole (n+1)) :: copies n

def tree : Nat → Input
  | 0 => .any
  | n+1 => .arr (tree n) (tree n)

def leaves : Input → Nat
  | .field _ x => leaves x
  | .arr a b => leaves a + leaves b
  | _ => 1

theorem copies_sat (v n) : Sat v (copies n) tree := by
  induction n with
  | zero =>
    intro a b p
    simp [copies] at p
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact refl _ _
  | succ n ih =>
    intro a b p
    simp only [copies,List.mem_cons,Prod.mk.injEq] at p
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|m
    · exact refl _ _
    · exact refl _ _
    · exact ih _ _ m

theorem forced_tree {v n ρ} (sat : Sat v (copies n) ρ) : ρ n = tree n := by
  induction n with
  | zero => exact antisymm (sat _ _ (.head _)) (sat _ _ (.tail _ (.head _)))
  | succ n ih =>
    have prev := ih (fun a b m => sat _ _ (.tail _ (.tail _ m)))
    have eq := antisymm (sat _ _ (.head _)) (sat _ _ (.tail _ (.head _)))
    simpa only [I.read,prev,tree] using eq

theorem copies_size (n) :
    (copies n).length = 2*n+2 ∧ (nodes (copies n)).length ≤ 8*n+4 := by
  have bounds : (copies n).length = 2*n+2 ∧
      ((copies n).flatMap fun e => parts e.1 ++ parts e.2).length = 8*n+4 := by
    induction n with
    | zero => decide
    | succ n ih =>
      simp only [copies,List.length_cons,List.flatMap_cons,List.length_append,parts,
        List.length_nil] at *
      exact ⟨by omega,by omega⟩
  refine ⟨bounds.1,?_⟩
  rw [← bounds.2]
  exact count_subset (nodes_nodup _) (fun _ h => List.mem_eraseDups.mp h)

theorem forced_leaves {v n ρ} (sat : Sat v (copies n) ρ) : leaves (ρ n) = 2^n := by
  rw [forced_tree sat]
  clear sat
  induction n with
  | zero => rfl
  | succ n ih => rw [tree,leaves,ih,Nat.pow_succ,Nat.mul_two]

end Fresh.Interval.Rigid.Pair
