import Fresh.CapturedLet

/-!
A second occurrence of the same method name, now on the inner parameter.
The local dot is a fixed-result role. Its declaration supplies the result
type at the RHS, and each use supplies the dictionary for its own input.
-/
namespace Fresh.CapturedMethod
open Deferred Associated Capture

structure Use where
  call : CallSite
  nested : List Input

def Use.inputs (u : Use) := u.call.site.arg :: u.nested

namespace Definition

/-- For this entrypoint #3 in the supplied body refers to y.k. Other
    environment entries follow it. The captured path still ends in k. -/
def withLocal (f : Definition) (r : Nat) : Definition :=
  { f with env := .ground (.atom (f.catalog.lib.scope.result r f.query.last)) :: f.env }

def localRole (f : Definition) : Option Nat := do
  let k := f.query.last
  let r ← Qualified.unique (f.catalog.lib.scope.roles k)
  if f.catalog.returnsValue r k then none else some r

def localSchema (f : Definition) (r : Nat) : Schema :=
  .last (.role r (f.catalog.lib.scope.result r f.query.last))

def runBoth (f : Definition) (ρ : Assignment) (w : Context)
    (rhs : List Input) (uses : List Use) : Option (Evidence × List Ty × List Evidence) := do
  let r ← f.localRole
  let (a, ts) ← (f.withLocal r).run ρ w rhs (uses.map Use.inputs)
  let es ← execute f.catalog (uses.map Use.call) (.qualified (f.localSchema r))
  return (a, ts, es)

theorem local_exact (f : Definition) (r) :
    f.localRole = some r ↔ Qualified.Only (f.catalog.lib.scope.roles f.query.last) r ∧
      f.catalog.returnsValue r f.query.last = false := by
  simp [localRole, Option.bind_eq_some_iff, Qualified.unique_exact]

/-- All declarations and the outer evidence are fixed before the uses.
    The same argument determines the local binder and its role goal. -/
theorem both_exact (f : Definition) (ρ w rhs uses a ts es) :
    f.runBoth ρ w rhs uses = some (a, ts, es) ↔
      (∃ p, Selected f.catalog f.group f.query p ∧
        Served f.catalog f.query.last (w.atInput (ρ f.slot)) p a) ∧
      ∃ r, Qualified.Only (f.catalog.lib.scope.roles f.query.last) r ∧
        f.catalog.returnsValue r f.query.last = false ∧
        (rhs :: uses.map Use.inputs).mapM
          (synth (resultType a :: concrete ρ (f.withLocal r).outer) (.lam f.body)).instantiate =
            some ts ∧
        Calls f.catalog f.query.last (f.localSchema r) (uses.map Use.call) es := by
  rw [← resolve_exact]
  have runAt (r) :
      (f.withLocal r).run ρ w rhs (uses.map Use.inputs) = some (a, ts) ↔
        f.capture ρ w = some a ∧
        (rhs :: uses.map Use.inputs).mapM
          (synth (resultType a :: concrete ρ (f.withLocal r).outer) (.lam f.body)).instantiate =
            some ts := by
    simp [run, scheme, Option.bind_eq_some_iff, run_eq, concrete, Symbolic.eval]
    rfl
  have check {r} (h : f.localRole = some r) :
      Binds f.catalog.decls f.query.last [] (f.localSchema r) := by
    obtain ⟨only, fixed⟩ := (local_exact _ _).mp h
    exact .fixed (fixed_binding (d := f.catalog) only) fixed
  simp only [runBoth, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, ⟨a', ts'⟩, h, es', he, rfl, rfl, rfl⟩
    obtain ⟨ha,ht⟩ := (runAt r).mp h
    obtain ⟨only,fixed⟩ := (local_exact _ _).mp hr
    exact ⟨ha, r, only, fixed, ht, (execute_qualified_exact (check hr) _ _).mp he⟩
  · rintro ⟨ha,r,only,fixed,ht,he⟩
    have hr := (local_exact _ _).mpr ⟨only,fixed⟩
    exact ⟨r, hr, (a,ts), (runAt r).mpr ⟨ha,ht⟩, es,
      (execute_qualified_exact (check hr) _ _).mpr he, rfl, rfl, rfl⟩

end Definition
end Fresh.CapturedMethod
