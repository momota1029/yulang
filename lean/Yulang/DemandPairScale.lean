import Yulang.DemandInterface

/-!
# An exponential finite choice eliminated by testing a fixed output

The source is always the closed function taking x to (x, x). Every
initial clause accepts its integer input both ways. Only the final
clause rejects it, also both ways. Count the failed product choices
in the original search and the nodes and probes of the new projection.
-/

namespace Yulang.Demand.Interface.PairScale

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralDecisions (nodes checkSigned checkSigned_exact)

abbrev M := model 0 Nat
abbrev C := Comp M
abbrev T := Ty 0 Nat
abbrev E := Expr Empty Nat (Fin 0)
abbrev Q := Circuit (Test (Fin 1) 0 Nat)

def sig : Empty → Signature M Nat := Empty.elim
def body : E := .pair (.var 0) (.var 0)
def input : C := (.base .int, [])
def clause (t : T) : T := .union (.pair t .top) (.pair .top t)
def result : Nat → T
  | 0 => clause (.base .str)
  | n + 1 => .inter (clause (.base .int)) (result n)

def goal (n : Nat) : C := (.arrow input.1 [] (result n) [], [])
def old (n : Nat) : Plan C := compile sig .full (.lam body) [] (goal n)
def output : Output (Fin 1) 0 Nat := .pair (.slot 0) (.slot 0)
def form : Form (Fin 1) 0 Nat := ⟨⟨output, .slot 0⟩, .yes⟩
def projected (n : Nat) := form.project (.atom (goal n))

/-- Follow the solver's short circuit through the delayed choices.
Each completed choice runs the ordinary empty-pool solver once. -/
def count : Plan C → Answer C × Nat
  | .fork f =>
    let (left, n) := count (f true)
    match left with
    | .yes => (.yes, n)
    | _ =>
      let (right, m) := count (f false)
      (left.either (fun _ => right), n + m)
  | p => (p.solve [], 1)

theorem count_exact (p : Plan C) : (count p).1 = p.solve [] := by
  induction p with
  | fork f ih =>
    rw [count, Plan.solve, ← ih true, ← ih false]
    cases count (f true) with
    | mk a n => cases a <;> rfl
  | _ => rfl

private theorem fork_count (f : Bool → Plan C) (m : Nat)
    (left : count (f true) = (.no, m)) (right : count (f false) = (.no, m)) :
    count (.fork f) = (.no, m * 2) := by
  rw [count, left, right, Nat.mul_two]
  rfl

private def Bad (p : T × T) : Prop := ¬ (Subtype input.1 p.1 ∧ Subtype input.1 p.2)

private def prepend (p q : T × T) : T × T := (.inter p.1 q.1, .inter p.2 q.2)

private theorem bad_prepend (p q : T × T) (bad : Bad q) : Bad (prepend p q) :=
  fun ok => bad ⟨.trans ok.1 (.interRight _ _), .trans ok.2 (.interRight _ _)⟩

private theorem choices (n : Nat) (k : T × T → Plan C)
    (reject : ∀ p, Bad p → count (Plan.under input (k p)) = (.no, 1)) :
    count (Plan.under input (choosePair (result n) k)) = (.no, 2 ^ (n + 1)) := by
  induction n generalizing k with
  | zero =>
    change count (.fork fun b => if b then Plan.under input (k (.base .str, .top))
      else Plan.under input (k (.top, .base .str))) = _
    exact fork_count _ 1 (reject _ fun h => int_not_str h.1) (reject _ fun h => int_not_str h.2)
  | succ n ih =>
    let tail := fun p => Plan.under input (choosePair (result n) fun q => k (prepend p q))
    have go (p : T × T) : count (tail p) = (.no, 2 ^ (n + 1)) :=
      ih _ (fun q bad => reject _ (bad_prepend p q bad))
    rw [Nat.pow_succ]
    change count (.fork fun b => if b then tail (.base .int, .top)
      else tail (.top, .base .int)) = _
    exact fork_count _ _ (go _) (go _)

private def use (p : T × T) : Plan C :=
  .joint (.require 0 (p.1, [])) (.require 0 (p.2, []))

private theorem reject (p : T × T) (bad : Bad p) :
    count (Plan.under input (use p)) = (.no, 1) := by
  simp only [Plan.under, use, Plan.require, Plan.restrict, outer, localDemands, List.all_cons,
    List.all_nil, Bool.and_true]
  split
  · rename_i left
    split
    · rename_i right
      exact False.elim (bad ⟨((checkComp_iff ..).mp left).1, ((checkComp_iff ..).mp right).1⟩)
    · rfl
  · rfl

private theorem old_eq (n : Nat) : old n = Plan.under input (choosePair (result n) use) := by
  unfold old compile body
  rw [compileWith]
  change Plan.under input (compileWith sig .full (.skip sig) (.pair (.var 0) (.var 0))
    [some input] (result n, [])) = _
  simp only [compileWith]
  rfl

theorem old_count (n : Nat) : count (old n) = (.no, 2 ^ (n + 1)) := by
  rw [old_eq]
  exact choices n use reject

theorem old_rejects (n : Nat) : (old n).solve [] = .no := by
  rw [← count_exact, old_count]

theorem target_nodes (n : Nat) : nodes (result n) = 8 * n + 7 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [result, nodes, ih]
    have : nodes (clause (.base .int)) = 7 := rfl
    omega

theorem built : build sig (Table.start 1 []) body = some form := rfl

private def choice (t : T) : Q := .either (.atom (.value 0 t)) (.atom (.value 0 t))

private def tests : Nat → Q
  | 0 => choice (.base .str)
  | n + 1 => .both (choice (.base .int)) (tests n)

private theorem test_eq (n : Nat) : output.test (result n) = tests n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Circuit.conj (choice (.base .int)) (output.test (result n)) = _
    rw [ih]
    cases n <;> rfl

private theorem projected_eq (n : Nat) : projected n =
    .both (.atom (.lo 0 input)) (.both (tests n) (.atom (.row 0 []))) := by
  change Circuit.conj .yes (.both (.atom (.lo 0 input))
    (Circuit.conj (output.test (result n)) (.atom (.row 0 [])))) = _
  rw [test_eq]
  cases n <;> rfl

theorem projected_size (n : Nat) :
    (projected n).nodeCount = 4 * n + 7 ∧ (projected n).atomCount = 2 * n + 4 := by
  have size : (tests n).nodeCount = 4 * n + 3 ∧ (tests n).atomCount = 2 * n + 2 := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      simp only [tests, choice, Circuit.nodeCount, Circuit.atomCount]
      omega
  rw [projected_eq]
  simp only [Circuit.nodeCount, Circuit.atomCount]
  omega

private theorem failed (n : Nat) (test : Test (Fin 1) 0 Nat → Bool)
    (clash : test (.value 0 (.base .str)) = false) :
    (projected n).eval test = false := by
  have last : (tests n).eval test = false := by
    induction n with
    | zero => simp [tests, choice, Circuit.eval, clash]
    | succ n ih => simp [tests, Circuit.eval, ih]
  rw [projected_eq]
  simp [Circuit.eval, last]

theorem probed (n : Nat) : Interface.probe (projected n) = some false := by
  unfold Interface.probe
  split
  rename_i v other selected
  rw [projected_eq] at selected
  have atZero : v 0 = input := by
    have eq := congrArg (fun z => z.1 0) selected
    exact eq.symm
  have empty : other = none := (congrArg Prod.snd selected).symm
  have mismatch : checkSigned (v 0).1 (.base .str) = false := by
    rw [atZero]
    exact Bool.eq_false_iff.mpr (fun ok => int_not_str ((checkSigned_exact ..).mp ok))
  rw [empty, failed n, failed n]
  · rfl
  · exact mismatch
  · exact mismatch

/-- No complete search is invoked. The bound concerns visited test atoms,
without the separate work of finding an anchor. -/
theorem probe_cost (n : Nat) :
    (Interface.survey (projected n)).1 = some false ∧
    (Interface.survey (projected n)).2 ≤ 8 * n + 16 := by
  obtain ⟨eq, bound⟩ := Interface.survey_exact (projected n)
  rw [(projected_size n).2] at bound
  exact ⟨eq.trans (probed n), by omega⟩

/-- A single known arrow goes directly to instantiation. Each passing
clause visits only its first atom. The last clause visits both. -/
theorem direct_count (n : Nat) :
    form.measure (fun _ => input) (result n, []) = (false, n + 2) := by
  have run : (tests n).measure (Test.check (fun _ => input)) = (false, n + 2) := by
    induction n with
    | zero =>
      have clash : Test.check (fun _ => input) (.value (0 : Fin 1) (.base .str)) = false :=
        Bool.eq_false_iff.mpr (fun h => int_not_str ((Test.check_iff ..).mp h))
      simp [tests, choice, Circuit.measure, clash]
    | succ n ih =>
      have ok : Test.check (fun _ => input) (.value (0 : Fin 1) (.base .int)) = true :=
        (Test.check_iff ..).mpr (.refl _)
      have left : (choice (.base .int)).measure (Test.check (fun _ => input)) = (true, 1) := by
        simp [choice, Circuit.measure, ok]
      rw [tests, Circuit.measure, left, ih]
      simp
      omega
  have shape : form.port.test (result n, []) = .both (tests n) (.atom (.row 0 [])) := by
    change Circuit.conj (output.test (result n)) (.atom (.row 0 [])) = _
    rw [test_eq]
    cases n <;> rfl
  rw [Form.measure, shape, Circuit.measure, run]
  simp [form, Circuit.measure]

theorem attempted (n : Nat) (limits : Symbolic.Limits) :
    attempt sig limits (.lam body) [] (.require 0 (goal n)) = some false := by
  have known : peel 1 (goal n) = some ((fun _ => input), (result n, [])) := by
    change some ((fun i : Fin 1 => #[input][i.val]), (result n, [])) = _
    congr 2
    funext i
    obtain ⟨i,h⟩ := i
    have : i = 0 := by omega
    subst i
    rfl
  change (match peel 1 (goal n) with
    | some (v,t) => some (form.instantiate v t)
    | none => form.answer limits.maxPairs (.atom (goal n))) = _
  rw [known]
  change some (form.instantiate (fun _ => input) (result n, [])) = _
  rw [← (form.measure_exact _ _).1, direct_count]

theorem rejected (n : Nat) :
    ¬ Typing M (rowView 0 Nat) sig [] (.lam body) (goal n) := by
  intro ok
  have sat : (old n).Holds emptyEnv := (closed_iff ..).mpr ok
  have impossible := (Plan.solve_exact [] _).mpr sat
  rw [old_rejects] at impossible
  exact impossible
end Yulang.Demand.Interface.PairScale
