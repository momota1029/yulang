import Fresh.IntervalRoleSolver

/-!
The two declaration checks of §6.3 characterize strict decrease for
every finite ground substitution. This is a statement about a single
edge, not a necessary condition for termination of an entire registry.
-/
namespace Fresh.Interval.Where
open Named (Tree Term Value eval)
open Scc.Constrained (vars)

structure Pattern where
  role : Nat
  args : List Term
  deriving Repr, DecidableEq

structure Goal where
  role : Nat
  args : List Value
  deriving Repr, DecidableEq

def Pattern.apply (p : Pattern) (σ : Named.Env) : Goal := ⟨p.role,p.args.map (eval σ)⟩

def nodes {α} : Tree α → Nat
  | .app _ a => nodes a + 1
  | .arr a b => nodes a + nodes b + 1
  | _ => 1

def Pattern.mass (p : Pattern) := (p.args.map nodes).sum
def Goal.mass (g : Goal) := (g.args.map nodes).sum
def Pattern.variables (p : Pattern) := p.args.flatMap vars

def Smaller (c h : Pattern) :=
  c.mass < h.mass ∧ ∀ i, c.variables.count i ≤ h.variables.count i

def smaller (c h : Pattern) :=
  decide (c.mass < h.mass) &&
    c.variables.all fun i => decide (c.variables.count i ≤ h.variables.count i)

theorem smaller_exact (c h) : smaller c h = true ↔ Smaller c h := by
  simp only [smaller,Smaller,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro all i
    by_cases m : i ∈ c.variables
    · exact all i m
    · rw [List.count_eq_zero_of_not_mem m]; exact Nat.zero_le _
  · exact fun all i _ => all i

theorem Smaller.captured {c h} (ok : Smaller c h) {i} (m : i ∈ c.variables) :
    i ∈ h.variables :=
  List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr m) (ok.2 i))

def excess (σ : Named.Env) (xs : List Nat) := (xs.map fun i => nodes (σ i) - 1).sum

theorem nodes_eval (σ t) : nodes (eval σ t) = nodes t + excess σ (vars t) := by
  induction t with
  | var i =>
    have pos : 0 < nodes (σ i) := by cases σ i <;> simp [nodes]
    simp [eval,nodes,vars,excess]
    omega
  | app name t ih =>
    simp only [eval,nodes,vars,ih]
    omega
  | arr a b ha hb =>
    simp only [eval,nodes,vars,ha,hb,excess,List.map_append,List.sum_append]
    omega
  | _ => simp [eval,nodes,vars,excess]

theorem mass_apply (p : Pattern) (σ) :
    (p.apply σ).mass = p.mass + excess σ p.variables := by
  obtain ⟨i,xs⟩ := p
  induction xs with
  | nil => simp [Goal.mass,Pattern.apply,Pattern.mass,excess,Pattern.variables]
  | cons x xs ih =>
    simp only [Goal.mass,Pattern.apply,Pattern.mass,Pattern.variables,List.map_cons,
      List.flatMap_cons,List.sum_cons,nodes_eval,excess,List.map_append,List.sum_append] at ih ⊢
    omega

theorem excess_le (σ) {xs ys} (le : ∀ i : Nat, xs.count i ≤ ys.count i) :
    excess σ xs ≤ excess σ ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have pos := le x
    rw [List.count_cons_self] at pos
    obtain ⟨l,r,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp
      (Nat.lt_of_lt_of_le (Nat.succ_pos _) pos))
    have rest : ∀ i, xs.count i ≤ (l ++ r).count i := by
      intro i
      have h := le i
      simp only [List.count_cons,List.count_append] at h ⊢
      omega
    have sub := ih rest
    simp only [excess,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at sub ⊢
    omega

theorem Smaller.decreases {c h} (ok : Smaller c h) (σ) :
    (c.apply σ).mass < (h.apply σ).mass := by
  rw [mass_apply,mass_apply]
  exact Nat.add_lt_add_of_lt_of_le ok.1 (excess_le σ ok.2)

private def tall : Nat → Value
  | 0 => .atom .int
  | n+1 => .app "F" (tall n)

private theorem tall_nodes (n) : nodes (tall n) = n + 1 := by
  induction n <;> simp_all [tall,nodes]

private def spike (i n : Nat) : Named.Env := fun k => if k = i then tall n else .any

private theorem spike_exact (i n xs) : excess (spike i n) xs = xs.count i * n := by
  induction xs with
  | nil => simp [excess]
  | cons x xs ih =>
    change nodes (spike i n x) - 1 + excess (spike i n) xs = _
    rw [ih]
    by_cases eq : x = i
    · subst x
      rw [List.count_cons_self,Nat.add_mul,Nat.one_mul,spike,ite_eq_left rfl,tall_nodes,Nat.add_sub_cancel,Nat.add_comm]
    · rw [List.count_cons_of_ne eq,spike,ite_eq_right eq]; exact Nat.zero_add _

theorem universal (c h : Pattern) :
    smaller c h = true ↔ ∀ σ, (c.apply σ).mass < (h.apply σ).mass := by
  rw [smaller_exact]
  refine ⟨fun ok => ok.decreases,?_⟩
  intro all
  have test (i n) := all (spike i n)
  simp only [mass_apply,spike_exact] at test
  constructor
  · simpa using test 0 0
  · intro i
    apply Nat.le_of_not_gt
    intro lt
    have large := Nat.mul_le_mul_right h.mass (show h.variables.count i + 1 ≤ c.variables.count i from lt)
    rw [Nat.add_mul,Nat.one_mul] at large
    have bad := test i h.mass
    omega

end Fresh.Interval.Where
