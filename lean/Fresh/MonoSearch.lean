import Fresh.EffectLinkConservative

/-! Search in the same order as full inference, retaining only a
    reversed prefix of the route. Check prefix feasibility just before
    branching, so the final solve is left to the consumer of a route.
    No choice of witness for a prefix restricts subsequent calls. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Fresh.Interval

variable {fs : Functions} {g : Scc.Group} {x : Scc.Output}

theorem find_flat {A B C : Type} (f : B → Option C) (k : A → List B) (l : List A) :
    (l.flatMap k).findSome? f = l.findSome? (fun a => (k a).findSome? f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.findSome?_append,ih,List.findSome?_cons]
    cases (k a).findSome? f <;> rfl

namespace Uses
variable {A : Type}

def search (x : Scc.Output) (accept : Route → Option A) : Uses fs → Route → Option A
  | .result _, rev => accept rev.reverse
  | .letVal _ _ b, rev | .apply _ _ _ b, rev | .call _ _ _ b, rev => b.search x accept rev
  | .invoke _ i _ b, rev =>
    if keep x rev then
      signatures.findSome? fun sig => b.search x accept ((i,sig) :: rev)
    else none

theorem search_eq (run : Scc.Online.infer g = some x)
    (accept : Route → Option A)
    (valid : ∀ route a, accept route = some a → available x route = true)
    (b : Uses fs) (rev : Route) :
    b.search x accept rev = b.routes.findSome? (fun tail => accept (rev.reverse ++ tail)) := by
  induction b generalizing rev with
  | result =>
    rw [search,routes,List.findSome?_cons,List.append_nil]
    cases accept rev.reverse <;> rfl
  | letVal _ _ _ ih | apply _ _ _ _ ih | call _ _ _ _ ih => exact ih rev
  | invoke _ i _ b ih =>
    rw [search,keep_eq run]
    split
    · simp only [routes,find_flat,List.findSome?_map,Function.comp_def,ih,
        List.reverse_cons,List.append_assoc,List.singleton_append]
    next bad =>
      symm
      apply List.findSome?_eq_none_iff.mpr
      intro tail _
      cases h : accept (rev.reverse ++ tail) with
      | none => rfl
      | some a =>
        have sub : rev ⊆ rev.reverse ++ tail :=
          fun _ hit => List.mem_append_left _ (List.mem_reverse.mpr hit)
        exact False.elim (bad (available_subset run sub (valid _ _ h)))

end Uses

namespace Block
variable (e : Block)

def firstResult : Option (Result e.size) :=
  match Scc.Online.infer e.group with
  | none => none
  | some x => e.body.search x (e.attempt x) []

/-- Equality of complete reports, including the capture witness. -/
theorem firstResult_eq : e.firstResult = e.infer.head? := by
  rw [firstResult,infer]
  cases run : Scc.Online.infer e.group with
  | none => rfl
  | some out =>
    have valid (route : Route) (a) (hit : e.attempt out route = some a) :
        available out route = true := by
      obtain ⟨_,_,_,w,_,_,eq,_⟩ := (e.attempt_exact ..).mp hit
      exact Option.isSome_iff_exists.mpr ⟨w,eq⟩
    exact (Uses.search_eq run _ valid e.body []).trans List.head?_filterMap.symm

theorem firstResult_mem {r} (h : e.firstResult = some r) : r ∈ e.infer := by
  rw [firstResult_eq] at h
  exact List.mem_of_mem_head? h

theorem firstResult_none : e.firstResult = none ↔ ¬ e.HasSolution := by
  rw [firstResult_eq,List.head?_eq_none_iff,e.failed]

end Block
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
