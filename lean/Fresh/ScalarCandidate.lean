import Fresh.ScalarTwoPass

/-! A nonempty capture list can couple the signatures of two calls.
    Independent singleton probes still overapproximate the solutions.
    Validate the first candidate once. Only a failed joint validation
    can require backtracking. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
open Fresh.Interval Independent

variable {g : Scc.Group} {x : Scc.Output} (s : Store) (b : Uses [])

def validateRoute (x : Scc.Output) (a : Answer) : Option Choice :=
  (x.exports.solve (requests a.1)).map (fun w => ⟨a.1,a.2,w⟩)

theorem accepts_candidate (ok : Scc.Online.infer g = some x) (r : Route) :
    let t := Independent.prepare g x (b.firstPath.map Prod.fst)
    (testRoute t (initial s) b r).bind (validateRoute x) = accept s b x r := by
  intro t
  rw [testRoute,accept]
  cases h : x.exports.solve (requests r) with
  | none =>
    cases permits t r <;> cases run (initial s) b r <;> simp [validateRoute,h]
  | some w =>
    have valid : available x r = true := Option.isSome_iff_exists.mpr ⟨_,h⟩
    have allowed : permits t r = true := by
      rw [permits,List.all_eq_true]
      intro d e
      rw [decide_eq_true_eq]
      have same : profile (trimmed g x) d.1 = profile x d.1 := by
        unfold profile; exact List.filter_congr fun _ _ => trimmed_eq ok _
      unfold t Independent.prepare offered
      rw [survey_read,Fresh.Mono.Index.read_empty,Option.none_or,same]
      split
      · exact List.mem_filter.mpr ⟨exhaustive _,available_subset ok
          (List.cons_subset.mpr ⟨e,List.nil_subset _⟩) valid⟩
      · exact exhaustive _
    rw [ite_eq_left allowed]
    cases run (initial s) b r <;> simp [validateRoute,h]

/-- A failed local search excludes all solutions. A locally valid
    route whose type captures disagree is not evidence against later routes. -/
def validateFirst (g : Scc.Group) (x : Scc.Output) : Option Choice :=
  match fastChoice s b g x with
  | none => none
  | some a =>
    match validateRoute x a with
    | some v => some v
    | none => choose g s b x

private theorem first_checked (f : Route → Option Answer) (xs : List Route)
    (eq : ∀ r, (f r).bind (validateRoute x) = accept s b x r) :
    match xs.findSome? f with
    | none => xs.findSome? (accept s b x) = none
    | some a => ∀ c, validateRoute x a = some c → xs.findSome? (accept s b x) = some c := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.findSome?_cons,List.findSome?_cons,← eq r]
    cases f r with
    | none => exact ih
    | some a =>
      intro c h
      rw [Option.bind_some,h]

theorem validateFirst_eq (ok : Scc.Online.infer g = some x) :
    validateFirst s b g x = choose g s b x := by
  let t := Independent.prepare g x (b.firstPath.map Prod.fst)
  have first := first_checked s b (x := x) (testRoute t (initial s) b)
    b.routes (accepts_candidate s b ok)
  change (match firstRoute t (initial s) b with
    | none => _
    | some a => ∀ c, validateRoute x a = some c → _) at first
  rw [validateFirst,fastChoice,twoPass_eq,choose_first s b ok]
  cases found : firstRoute t (initial s) b with
  | none => rw [found] at first; exact first.symm
  | some a =>
    rw [found] at first
    dsimp only
    cases h : validateRoute x a with
    | some c => exact (first c h).symm
    | none => rfl

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
