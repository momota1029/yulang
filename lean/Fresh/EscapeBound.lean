import Fresh.EscapeCompile

/-! Count VM invocations separately from VM steps. Each application
    adds one invocation to create a closure and one to enter it.
    Suspending a stage saves the remaining context. -/
namespace Fresh.Effect.Branch.Escape
variable {n : Nat}

def Expr.depth : Expr n → Nat
  | .eval _ => 0
  | .apply _ x => x.depth + 1

def Expr.erase : Expr n → Program n
  | .eval x => .eval (Machine.emit x)
  | .apply f x => .apply f.emit x.erase

theorem emitted {x : Expr n} {s p} (hit : x.compile = some (s,p)) :
    p = x.erase ∧ p.stages = 2*x.depth+1 := by
  induction x generalizing s p with
  | eval x =>
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact ⟨rfl,rfl⟩
  | apply f x ih =>
    simp only [Expr.compile,Source.compile,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨⟨_,_⟩,arg,⟨_,_⟩,⟨_,_,_,_,e⟩,eq⟩ := hit
    cases e
    cases eq
    obtain ⟨rfl,count⟩ := ih arg
    refine ⟨rfl,?_⟩
    rw [Program.stages,Expr.depth,count]
    omega

def cost (d : Nat) : Nat → State n → Option (Answer n) × Nat
  | 0, _ => (none,0)
  | l+1, q =>
    match step d q with
    | none => (none,1)
    | some (.exit a) => (some a,1)
    | some (.jump r) =>
      let (a,k) := cost d l r
      (a,k+1)

theorem cost_exact (d l) (q : State n) :
    (cost d l q).1 = drive d l q ∧ (cost d l q).2 ≤ l := by
  induction l generalizing q with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ l ih =>
    rw [cost,drive]
    cases step d q with
    | none => exact ⟨rfl,Nat.le_add_left ..⟩
    | some e =>
      cases e with
      | exit => exact ⟨rfl,Nat.le_add_left ..⟩
      | jump r => exact ⟨(ih r).1,Nat.succ_le_succ (ih r).2⟩

theorem initial_cost {x : Expr n} {s p} (hit : x.compile = some (s,p)) (d) :
    let q := enter [] p
    (cost d q.1.count q).1 = observe d q ∧
    (cost d q.1.count q).2 * d ≤ (2*x.depth+1) * d := by
  have len : (enter [] p).1.count = 2*x.depth+1 := by
    simp [enter_count,(emitted hit).2]
  exact ⟨(cost_exact ..).1,Nat.mul_le_mul_right d (Nat.le_trans (cost_exact ..).2 (Nat.le_of_eq len))⟩

end Fresh.Effect.Branch.Escape
