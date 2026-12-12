import Fresh.ScalarForward

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
open Fresh.Interval Independent

theorem same_targets {fs} (b : Uses fs) (r : Route) (m : r ∈ b.routes) :
    r.map Prod.fst = b.firstPath.map Prod.fst := by
  induction b generalizing r with
  | result => obtain rfl : r = [] := List.mem_singleton.mp m; rfl
  | letVal _ _ _ ih | call _ _ _ _ ih | apply _ _ _ _ ih => exact ih r m
  | invoke x j a b ih =>
    obtain ⟨sig,r,h,rfl⟩ := (Uses.invoke_routes ..).mp m
    rw [Uses.firstPath,List.map_cons,List.map_cons,ih r h]

def Choice.answer (a : Choice) : Answer := (a.route,a.output)

private theorem view_inj (k : Nat) (a b : Choice) (h : a.view k = b.view k) : a = b := by
  cases a with
  | mk r c w =>
    cases b with
    | mk z d v =>
      simp only [Choice.view,Prod.mk.injEq] at h
      obtain ⟨rfl,eq,_,rfl⟩ := h
      have val := congrArg Fin.val eq
      cases c <;> cases d <;> first | rfl | contradiction

variable {g : Scc.Group} {x : Scc.Output} (s : Store) (b : Uses [])

theorem choose_first (found : Scc.Online.infer g = some x) :
    choose g s b x = b.routes.findSome? (accept s b x) := by
  have eq := select_eq g s b
  rw [select,found,Option.bind_some,← Block.firstResult_eq,Block.firstResult] at eq
  change _ = ((match Scc.Online.infer g with
    | none => none
    | some y => b.search y ((client g s b).attempt y) []).map view) at eq
  rw [found] at eq
  have both := search_eq g s b found
  rw [Uses.search_eq found _ (accepts s b x)] at both
  have same := eq.trans both.symm
  simp only [List.reverse_nil,List.nil_append] at same
  cases l : choose g s b x <;> cases r : b.routes.findSome? (accept s b x) <;>
    rw [l,r] at same <;> first | rfl | contradiction | exact congrArg some (view_inj _ _ _ (Option.some.inj same))

def fastChoice (g : Scc.Group) (x : Scc.Output) : Option Answer :=
  twoPass (Independent.prepare g x (b.firstPath.map Prod.fst)) (initial s) b

theorem fastChoice_eq (found : Scc.Online.infer g = some x) (closed : g.captured = []) :
    fastChoice s b g x = (choose g s b x).map Choice.answer := by
  let t := Independent.prepare g x (b.firstPath.map Prod.fst)
  have test (r : Route) (mem : r ∈ b.routes) :
      testRoute t (initial s) b r = (accept s b x r).map Choice.answer := by
    have cover : r.map Prod.fst ⊆ b.firstPath.map Prod.fst :=
      (same_targets b r mem) ▸ List.Subset.refl _
    rw [testRoute,permits_eq found closed cover,available,accept]
    cases run (initial s) b r <;> cases x.exports.solve (requests r) <;> rfl
  rw [fastChoice,twoPass_eq,firstRoute,choose_first s b found,List.map_findSome?]
  suffices h : ∀ rs : List Route, rs ⊆ b.routes →
      rs.findSome? (testRoute t (initial s) b) =
        rs.findSome? (Option.map Choice.answer ∘ accept s b x) from h _ (List.Subset.refl _)
  intro rs
  induction rs with
  | nil => intro _; rfl
  | cons r rs ih =>
    intro sub
    obtain ⟨mem,rest⟩ := List.cons_subset.mp sub
    rw [List.findSome?_cons,List.findSome?_cons,test _ mem,ih rest]
    rfl

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
