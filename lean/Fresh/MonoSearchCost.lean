import Fresh.MonoSearch

/-! Count complete-route attempts and prefix tests made before
    returning the first successful report. Each use of keep counts
    once, including its empty-prefix shortcut. These are counts of
    calls, excluding their internal solver and list traversal costs. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Fresh.Interval

structure Meter (A : Type) where
  result : Option A
  leaves : Nat
  tests : Nat

namespace Meter
variable {A B : Type}

def test (m : Meter A) : Meter A := {m with tests := m.tests + 1}

def choose (f : B → Meter A) : List B → Meter A
  | [] => ⟨none,0,0⟩
  | x :: xs =>
    let m := f x
    match m.result with
    | some _ => m
    | none =>
      let more := choose f xs
      ⟨more.result,m.leaves + more.leaves,m.tests + more.tests⟩

theorem choose_eq (f : B → Meter A) (xs : List B) :
    (choose f xs).result = xs.findSome? (fun x => (f x).result) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [choose,List.findSome?_cons]
    cases h : (f x).result with
    | none => exact ih
    | some => exact h

theorem choose_bound (f : B → Meter A) (xs : List B) {l t : Nat}
    (bound : ∀ x, (f x).leaves ≤ l ∧ (f x).tests ≤ t) :
    (choose f xs).leaves ≤ xs.length * l ∧ (choose f xs).tests ≤ xs.length * t := by
  induction xs with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons x xs ih =>
    have h := bound x
    rw [choose,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    cases (f x).result with
    | none =>
      rw [Nat.add_comm (xs.length * l),Nat.add_comm (xs.length * t)]
      exact ⟨Nat.add_le_add h.1 ih.1,Nat.add_le_add h.2 ih.2⟩
    | some =>
      exact ⟨Nat.le_trans h.1 (Nat.le_add_left _ _),Nat.le_trans h.2 (Nat.le_add_left _ _)⟩

end Meter

variable {fs : Functions} {g : Scc.Group} {x : Scc.Output}

def internalNodes : Nat → Nat
  | 0 => 0
  | n+1 => 4 * internalNodes n + 1

theorem internalNodes_eq (n : Nat) : 3 * internalNodes n + 1 = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [internalNodes,Nat.pow_succ,← ih]; omega

namespace Uses
variable {A : Type}

def measure (x : Scc.Output) (accept : Route → Option A) : Uses fs → Route → Meter A
  | .result _, rev => ⟨accept rev.reverse,1,0⟩
  | .letVal _ _ b, rev | .apply _ _ _ b, rev | .call _ _ _ b, rev => b.measure x accept rev
  | .invoke _ i _ b, rev =>
    if keep x rev then
      (Meter.choose (fun sig => b.measure x accept ((i,sig) :: rev)) signatures).test
    else ⟨none,0,1⟩

theorem measure_eq (x : Scc.Output) (accept : Route → Option A) (b : Uses fs) (rev : Route) :
    (b.measure x accept rev).result = b.search x accept rev := by
  induction b generalizing rev with
  | result => rfl
  | letVal _ _ _ ih | apply _ _ _ _ ih | call _ _ _ _ ih => exact ih rev
  | invoke _ i _ b ih =>
    rw [measure,search]
    split
    · simp only [Meter.test,Meter.choose_eq,ih]
    · rfl

theorem measure_bound (x : Scc.Output) (accept : Route → Option A) (b : Uses fs) (rev : Route) :
    (b.measure x accept rev).leaves ≤ 4 ^ b.crossings ∧
      (b.measure x accept rev).tests ≤ internalNodes b.crossings := by
  induction b generalizing rev with
  | result => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | letVal _ _ _ ih | apply _ _ _ _ ih | call _ _ _ _ ih => exact ih rev
  | invoke _ i _ b ih =>
    rw [measure,crossings,internalNodes,Nat.pow_succ,Nat.mul_comm _ 4]
    split
    · obtain ⟨l,t⟩ := Meter.choose_bound
        (fun sig => b.measure x accept ((i,sig) :: rev)) signatures (fun _ => ih _)
      exact ⟨l,Nat.succ_le_succ t⟩
    · exact ⟨Nat.zero_le _,Nat.succ_le_succ (Nat.zero_le _)⟩

def firstPath : Uses fs → Route
  | .result _ => []
  | .letVal _ _ b | .apply _ _ _ b | .call _ _ _ b => b.firstPath
  | .invoke _ i _ b => (i,⟨.int,.int⟩) :: b.firstPath

theorem measure_fast (run : Scc.Online.infer g = some x)
    (accept : Route → Option A) (valid : ∀ route a, accept route = some a → available x route = true)
    (b : Uses fs) (rev : Route) (a : A) (ok : accept (rev.reverse ++ b.firstPath) = some a) :
    b.measure x accept rev = ⟨some a,1,b.crossings⟩ := by
  induction b generalizing rev with
  | result =>
    rw [firstPath,List.append_nil] at ok
    rw [measure,ok]
    rfl
  | letVal _ _ _ ih | apply _ _ _ _ ih | call _ _ _ _ ih => exact ih rev ok
  | invoke _ i _ b ih =>
    have sub : rev ⊆ rev.reverse ++ (i,⟨.int,.int⟩) :: b.firstPath :=
      fun _ hit => List.mem_append_left _ (List.mem_reverse.mpr hit)
    have viable := available_subset run sub (valid _ _ ok)
    have hit := ih ((i,⟨.int,.int⟩) :: rev) (by
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ok)
    rw [measure,keep_eq run,viable,ite_eq_left rfl,signatures,Meter.choose]
    simp only [hit,Meter.test,crossings]

end Uses

namespace Block
variable (e : Block)

def metered : Meter (Result e.size) :=
  match Scc.Online.infer e.group with
  | none => ⟨none,0,0⟩
  | some out => e.body.measure out (e.attempt out) []

theorem metered_eq : e.metered.result = e.firstResult := by
  rw [metered,firstResult]
  cases Scc.Online.infer e.group with
  | none => rfl
  | some out => exact e.body.measure_eq out (e.attempt out) []

theorem metered_bound :
    e.metered.leaves ≤ 4 ^ e.body.crossings ∧
      3 * e.metered.tests + 1 ≤ 4 ^ e.body.crossings := by
  suffices h : e.metered.leaves ≤ 4 ^ e.body.crossings ∧
      e.metered.tests ≤ internalNodes e.body.crossings by
    exact ⟨h.1,by rw [← internalNodes_eq]; exact Nat.succ_le_succ (Nat.mul_le_mul_left 3 h.2)⟩
  rw [metered]
  cases Scc.Online.infer e.group with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some out => exact e.body.measure_bound out (e.attempt out) []

theorem metered_fast {r} (hit : r ∈ e.infer) (first : r.route = e.body.firstPath) :
    e.metered = ⟨some r,1,e.body.crossings⟩ := by
  obtain ⟨run,_,⟨q,b,i⟩,w,ops⟩ := (e.inferred _).mp hit
  rw [metered,run]
  apply Uses.measure_fast run (e.attempt r.group) _ e.body [] r
  · change e.attempt r.group e.body.firstPath = some r
    rw [← first]
    exact (e.attempt_exact ..).mpr ⟨q,_,_,_,b,i,w,by rw [← ops]⟩
  · intro route a h
    obtain ⟨_,_,_,ρ,_,_,eq,_⟩ := (e.attempt_exact ..).mp h
    exact Option.isSome_iff_exists.mpr ⟨ρ,eq⟩

end Block
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
