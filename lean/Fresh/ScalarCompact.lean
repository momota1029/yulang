import Fresh.ScalarCompactRoute

/-! Route selection with pair queries, including the fallback after
    a shared capture invalidates the first local candidate. -/
namespace Fresh.Mono.Compact
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Fresh.Interval

def first (s : Store) (b : Uses []) (g : Scc.Group) (x : Scc.Output) :=
  let t := profiles (Independent.trimmed g x) .empty (b.firstPath.map Prod.fst)
  Local.twoPass t (Local.initial s) b

theorem first_eq (s b g x) : first s b g x = Local.fastChoice s b g x := by
  rw [first,profiles_eq]
  rfl

def select (s : Store) (b : Uses []) (g : Scc.Group) (x : Scc.Output) :
    Option Local.Choice := do
  let a ← first s b g x
  if g.captured.isEmpty then return ⟨a.1,a.2,fun _ => .any⟩
  match solve x.exports (requests a.1) with
  | some w => return ⟨a.1,a.2,w⟩
  | none => search x (accept s b x) b []

theorem select_eq {g x} (ok : Scc.Online.infer g = some x) (s b) :
    select s b g x =
      if g.captured.isEmpty then
        (Local.fastChoice s b g x).map fun v => Local.Choice.mk v.1 v.2 (fun _ => .any)
      else Local.validateFirst s b g x := by
  rw [select,first_eq,Local.validateFirst]
  cases Local.fastChoice s b g x with
  | none => simp
  | some a =>
    simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,solve_eq,
      Local.validateRoute,fallback ok]
    cases g.captured.isEmpty <;> cases x.exports.solve (requests a.1) <;> rfl

def compile (ds : Definitions) (s : Store) (b : Uses []) : Option ScalarProgram := do
  let x ← (resolve ds).result
  let a ← select s b ds.group x
  let body ← lower b a.route
  return ⟨body,s,assemble ds x.plan,a.output,a.witness⟩

theorem compile_eq (ds s b) : compile ds s b = fast ds s b := by
  rw [compile,fast,resolve_eq]
  cases ok : Scc.Online.infer ds.group with
  | none => rfl
  | some x =>
    simp only [Option.bind_eq_bind,Option.bind_some,select_eq ok]
    rw [show ds.group.captured = ds.captured from rfl]
    cases ds.captured.isEmpty <;> rfl

end Fresh.Mono.Compact
