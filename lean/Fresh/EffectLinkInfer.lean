import Fresh.EffectLinkLower

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Yulang Fresh.Interval

/-- All results retain their ambient constraint, together with a
    witness that this constraint is satisfiable. Choosing one witness
    during validation does not fix the captured variables. -/
structure Result (k : Nat) where
  group : Scc.Output
  route : Route
  witness : Named.Env
  report : Joint.Report k

def Result.Offers {k} (r : Result k) (ρ : Named.Env) :=
  (r.group.exports.query (requests r.route)).Sat r.group.exports.variance ρ

namespace Block
variable (e : Block)

def attempt (x : Scc.Output) (route : Route) : Option (Result e.size) := do
  let (q,n) ← match e.lower route with
    | .ready pair => some pair
    | _ => none
  let a ← q.infer
  let w ← x.exports.solve (requests route)
  pure ⟨x,route,w,⟨a,n,e.body.ops⟩⟩

def infer : List (Result e.size) :=
  match Scc.Online.infer e.group with
  | none => []
  | some x => e.body.routes.filterMap (e.attempt x)

theorem attempt_exact (x route r) :
    e.attempt x route = some r ↔
      ∃ q n a w, e.lower route = .ready (q,n) ∧ q.infer = some a ∧
        x.exports.solve (requests route) = some w ∧
        r = ⟨x,route,w,⟨a,n,e.body.ops⟩⟩ := by
  cases h : e.lower route with
  | wait | fail => simp [attempt,h]
  | ready pair =>
    obtain ⟨q,n⟩ := pair
    simp only [attempt,h,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Stage.ready.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨a,ok,w,h,rfl⟩
      exact ⟨_,_,a,w,⟨rfl,rfl⟩,ok,h,rfl⟩
    · rintro ⟨_,_,a,w,⟨rfl,rfl⟩,ok,h,rfl⟩
      exact ⟨a,ok,w,h,rfl⟩

theorem inferred (r) :
    r ∈ e.infer ↔
      Scc.Online.infer e.group = some r.group ∧ r.route ∈ e.body.routes ∧
      (∃ q, e.lower r.route = .ready (q,r.report.remaining) ∧
        q.infer = some r.report.answer) ∧
      r.group.exports.solve (requests r.route) = some r.witness ∧
      r.report.ops = e.body.ops := by
  have mem : r ∈ e.infer ↔ ∃ x, Scc.Online.infer e.group = some x ∧
      ∃ path ∈ e.body.routes, e.attempt x path = some r := by
    cases h : Scc.Online.infer e.group <;> simp [infer,h]
  rw [mem]
  simp only [attempt_exact]
  constructor
  · rintro ⟨x,ok,path,hit,q,n,a,w,b,i,s,rfl⟩
    exact ⟨ok,hit,⟨q,b,i⟩,s,rfl⟩
  · rintro ⟨ok,hit,⟨q,b,i⟩,s,eq⟩
    exact ⟨_,ok,_,hit,q,_,_,_,b,i,s,by rw [← eq]⟩

theorem introduce {route ρ q a n}
    (hit : route ∈ e.body.routes) (meetsGroup : Scc.Online.Meets e.group (requests route) ρ)
    (b : e.lower route = .ready (q,n)) (i : q.infer = some a) :
    ∃ r ∈ e.infer, r.Offers ρ ∧ r.report = ⟨a,n,e.body.ops⟩ := by
  obtain ⟨x,ok,sat⟩ := (Scc.Online.principal ..).mpr meetsGroup
  obtain ⟨w,solve⟩ := (Scc.Exports.solve_exact ..).mpr ⟨ρ,sat⟩
  exact ⟨⟨x,route,w,⟨a,n,e.body.ops⟩⟩,
    (e.inferred _).mpr ⟨ok,hit,⟨q,b,i⟩,solve,rfl⟩,sat,rfl⟩

theorem witnessed {r} (h : r ∈ e.infer) : r.Offers r.witness :=
  Scc.Exports.sound ((e.inferred _).mp h).2.2.2.1

end Block

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
