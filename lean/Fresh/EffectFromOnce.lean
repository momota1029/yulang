import Fresh.EffectFromReturn

/-! For pure expressions, binding the partial result and applying it
    once gives the same value as supplying that positional argument
    with the others. The initial C-style call must be nonempty. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source

theorem Returned.capture_append (xs body r vs ws env ps) :
    capture xs body r (vs ++ ws) env ps =
      (capture xs body r vs env ps).bind fun f => ws.foldlM (fun g v => g.apply v) f := by
  induction ps generalizing env with
  | nil => exact supply_append ..
  | cons p ps ih =>
    simp only [capture]
    cases select env r p with
    | none => rfl
    | some v => exact ih (set env p.name v)

theorem collect_more (env : Store) (xs : List (Arg Term)) (a : Term) :
    collect env (xs ++ [.pos a]) = (collect env xs).bind fun (row,vs) =>
      (a.run env).map fun v => (row,vs ++ [v]) := by
  induction xs with
  | nil => simp only [List.nil_append,collect,Arg.value]; cases a.run env <;> rfl
  | cons x xs ih =>
    rw [List.cons_append,collect,ih,collect]
    cases x.value.run env <;> cases collect env xs <;> cases a.run env <;> cases x <;> rfl

def LetCall.once (p : Program) (g : Nat) (a : Term) : LetCall :=
  ⟨g,p,.call g g a (.result g)⟩

theorem LetCall.once_run (p : Program) (g : Nat) (a : Term) :
    (once p g a).run = (p.start.bind fun f => (a.run empty).bind fun v => f.apply v) := by
  simp only [once,run]
  cases p.start with
  | none => rfl
  | some f =>
    have get (v : Returned) (env : Frame) : save env g v g = some v := by
      simp [save,overlay,single]
    simp only [Option.bind_eq_bind,Option.bind_some,Steps.run,get]
    cases f with
    | scalar v =>
      cases a.run empty <;> cases a.run (store (save empty g (.scalar v))) <;> rfl
    | closure env x xs body =>
      have blank : store (save empty g (.closure env x xs body)) = empty := by
        funext i
        by_cases e : g = i <;> simp [store,save,overlay,single,e,empty,Returned.value?]
      rw [blank]
      cases a.run empty with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        cases Returned.apply v (.closure env x xs body) <;> rfl

theorem LetCall.together (ps ns body head args g a) :
    (once ⟨ps,ns,body,.ordinary (.c (head :: args))⟩ g a).run =
      (Program.mk ps ns body (.ordinary (.c ((head :: args) ++ [.pos a])))).start := by
  rw [once_run]
  have run : Arguments.run empty (.ordinary (.c ((head :: args) ++ [.pos a]))) =
      collect empty ((head :: args) ++ [.pos a]) := rfl
  have first : Arguments.run empty (.ordinary (.c (head :: args))) = collect empty (head :: args) := rfl
  simp only [Program.start,Program.startAt,run,first,collect_more,Option.bind_eq_bind]
  cases collect empty (head :: args) with
  | none => rfl
  | some pair =>
    obtain ⟨row,vs⟩ := pair
    simp only [Option.bind_some]
    cases a.run empty with
    | none => cases Returned.capture ns body row vs empty ps <;> rfl
    | some v =>
      simp only [Option.bind_some,Option.map_some,Returned.capture_append]
      cases Returned.capture ns body row vs empty ps with
      | none => rfl
      | some f =>
        simp only [Option.bind_some,List.foldlM_cons]
        cases f.apply v <;> rfl

end Fresh.Effect.Branch.Regular.Nested.Args.Source
