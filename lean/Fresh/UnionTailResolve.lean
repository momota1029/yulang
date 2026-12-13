import Fresh.UnionTail

/-! Collect the value domains and rows of every possible tail result.
    Each dot chooses one handler for the entire receiver, before
    examining the next dot. No method contributes to its own input. -/
namespace Fresh.Interval.UnionFlow.Tail
open Fresh.Effect.Branch (Term Summary)
open Fresh.Effect.Branch.Method (Body Step)
variable {n : Nat}

open Fresh.Effect.Branch (Handler)

def gather : List (Term n) → Option (Summary n)
  | [] => some .empty
  | t :: ts => do
    let a ← t.infer {}
    let b ← gather ts
    return a.merge b

def Gathers : List (Term n) → Summary n → Prop
  | [],s => s = .empty
  | t :: ts,s => ∃ a b, t.Typing {} a ∧ Gathers ts b ∧ s = a.merge b

theorem gather_exact (ts : List (Term n)) (s) : gather ts = some s ↔ Gathers ts s := by
  induction ts generalizing s with
  | nil => simp [gather,Gathers,eq_comm]
  | cons t ts ih =>
    simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
      Term.exact,ih,Gathers]
    exact ⟨fun ⟨a,h,b,k,e⟩ => ⟨a,b,h,k,e.symm⟩,fun ⟨a,b,h,k,e⟩ => ⟨a,h,b,k,e.symm⟩⟩

theorem Gathers.requests {ts : List (Term n)} {s} (h : Gathers ts s) (o) :
    o ∈ s.row ↔ ∃ t ∈ ts, ∃ u, t.Typing {} u ∧ o ∈ u.row := by
  induction ts generalizing s with
  | nil => simp [show s = .empty from h,Summary.empty]
  | cons t ts ih =>
    obtain ⟨a,b,ty,k,rfl⟩ := h
    have unique {u} (e : t.Typing {} u) : u = a :=
      Option.some.inj (((t.exact ..).mpr e).symm.trans ((t.exact ..).mpr ty))
    rw [Summary.merge,List.mem_append,ih k]
    constructor
    · rintro (l | ⟨v,m,u,hu,e⟩)
      · exact ⟨t,.head _,a,ty,l⟩
      · exact ⟨v,.tail _ m,u,hu,e⟩
    · rintro ⟨v,m,u,hu,e⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact .inl (unique hu ▸ e)
      · exact .inr ⟨_,m,_,hu,e⟩

def select : List (Step n) → Summary n → Option (List (Body n))
  | [],s => if Action.boundary s then some [] else none
  | k :: ks,s => do
    let h ← k.choose s
    let t ← h.rules.infer {} s
    return h :: (← select ks t)

def Selects : List (Step n) → Summary n → List (Body n) → Prop
  | [],s,hs => Action.Closed s ∧ hs = []
  | k :: ks,s,hs => ∃ h t rest, k.Matches s h ∧ h.rules.Typing {} s t ∧
    Selects ks t rest ∧ hs = h :: rest

theorem select_exact (ks : List (Step n)) (s hs) :
    select ks s = some hs ↔ Selects ks s hs := by
  induction ks generalizing s hs with
  | nil =>
    simp only [select,Selects,← Action.boundary_exact]
    cases e : Action.boundary s <;> simp [eq_comm]
  | cons k ks ih =>
    simp only [select,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
      Step.exact,Handler.exact,ih,Selects]
    exact ⟨fun ⟨h,a,t,b,r,c,e⟩ => ⟨h,t,r,a,b,c,e.symm⟩,
      fun ⟨h,t,r,a,b,c,e⟩ => ⟨h,a,t,b,r,c,e.symm⟩⟩

abbrev Choices (n : Nat) := List (Nat × List (Body n))

def lookup (c : Choices n) (i : Nat) : List (Body n) := (c.lookup i).getD []

namespace Package
variable (p : Package n)

theorem requests {r s} (h : Gathers (p.exits r) s) (o) :
    o ∈ s.row ↔ ∃ i, Components.Path p.graph r i ∧
      ∃ t ∈ (p.decl i).part.leaves, ∃ u, t.Typing {} u ∧ o ∈ u.row := by
  simp only [h.requests,exit_iff]
  exact ⟨fun ⟨t,⟨i,m,k⟩,u,ty,e⟩ => ⟨i,m,t,k,u,ty,e⟩,
    fun ⟨i,m,t,k,u,ty,e⟩ => ⟨t,⟨i,m,k⟩,u,ty,e⟩⟩

def contexts (p : Package n) : List Nat → Option (Choices n)
  | [] => some []
  | r :: rs => do
    let s ← gather (p.exits r)
    let hs ← select (p.steps r) s
    return (r,hs) :: (← contexts p rs)

def Resolves (p : Package n) : List Nat → Choices n → Prop
  | [],c => c = []
  | r :: rs,c => ∃ s hs rest, Gathers (p.exits r) s ∧ Selects (p.steps r) s hs ∧
    p.Resolves rs rest ∧ c = (r,hs) :: rest

theorem contexts_exact (rs c) : p.contexts rs = some c ↔ p.Resolves rs c := by
  induction rs generalizing c with
  | nil => simp [contexts,Resolves,eq_comm]
  | cons r rs ih =>
    simp only [contexts,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
      gather_exact,select_exact,ih,Resolves]
    exact ⟨fun ⟨s,a,h,b,t,k,e⟩ => ⟨s,h,t,a,b,k,e.symm⟩,
      fun ⟨s,h,t,a,b,k,e⟩ => ⟨s,a,h,b,t,k,e.symm⟩⟩

theorem chosen {rs c} (ok : p.Resolves rs c) {r} (m : r ∈ rs) :
    ∃ s, Gathers (p.exits r) s ∧ Selects (p.steps r) s (lookup c r) := by
  induction rs generalizing c with
  | nil => contradiction
  | cons i is ih =>
    obtain ⟨s,h,t,a,b,k,rfl⟩ := ok
    by_cases same : r = i
    · subst r
      refine ⟨s,a,?_⟩
      have e : (i == i) = true := decide_eq_true (Eq.refl i)
      simp only [lookup,List.lookup_cons,e,Option.getD_some]
      exact b
    · have e : (r == i) = false := by
        cases h : r == i
        · rfl
        · exact False.elim (same (of_decide_eq_true h))
      simp only [lookup,List.lookup_cons,e]
      exact ih k ((List.mem_cons.mp m).resolve_left same)

end Package

end Fresh.Interval.UnionFlow.Tail
