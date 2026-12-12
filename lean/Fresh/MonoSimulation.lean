import Fresh.MonoTargets

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

def eval (table : Table) : Nat → Machine
  | 0 => fun _ _ => .timeout
  | fuel+1 => fun i x => match table.read i with
    | none => .stuck
    | some b => b.run (eval table fuel) x

variable {ds : Definitions} {plan : Scc.Plan}

theorem simulate_action (res : Scc.Online.Resolves ds.group [] ds.group.dots plan)
    {i a code} (mem : i ∈ ds.names) (arm : a ∈ (ds.body i).arms)
    (ok : (prepare i (ds.param i).ty a).resolve plan = some code)
    {f : Runner} {g : Machine} (ih : ∀ j ∈ ds.names, ∀ v, Sim (f j v) (g j (word v))) (v) :
    Sim (a.run plan f i (ds.param i).ty v) (code.run g (word v)) := by
  have sub := arm_targets res mem arm ok
  cases a with
  | ret a =>
    cases ok
    exact erase_arg a v
  | call j a =>
    cases ok
    exact (erase_arg a v).bind (g := g j) (ih j (sub (.head _)))
  | dot j k slot a =>
    obtain ⟨m,pick,hit⟩ := picks res mem arm
    rw [prepare,Part.resolve,pick] at ok
    cases ok
    rw [Action.run,pick]
    exact (erase_arg a v).bind (g := fun w => (g j w).bind (g m.target))
      (fun x => (ih j (sub (.head _)) x).bind (ih m.target (sub (.tail _ (.head _)))))

theorem simulate_body (res : Scc.Online.Resolves ds.group [] ds.group.dots plan)
    {i code} (mem : i ∈ ds.names) (ok : (sketch ds i).resolve plan = some code)
    {f : Runner} {g : Machine} (ih : ∀ j ∈ ds.names, ∀ v, Sim (f j v) (g j (word v))) (v) :
    Sim (((ds.body i).select v).bind (Action.run plan f i (ds.param i).ty v))
      (code.run g (word v)) := by
  cases e : ds.body i with
  | one a =>
    simp only [sketch,e,Draft.resolve,Draft.collect] at ok
    obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact simulate_action res mem (by rw [e]; exact .head _) h ih v
  | ifZero yes no =>
    simp only [sketch,e,Draft.resolve,Draft.collect] at ok
    obtain ⟨x,h,g'⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,t,rfl⟩ := Option.map_eq_some_iff.mp g'
    have l := simulate_action res mem (by rw [e]; exact .head _) h ih v
    have r := simulate_action res mem (by rw [e]; exact .tail _ (.head _)) t ih v
    cases v with
    | pack => trivial
    | scalar w =>
      cases w with
      | bit => trivial
      | num n =>
        rw [Body.select,Code.run,word,encode]
        split <;> assumption

theorem simulate (res : Scc.Online.Resolves ds.group [] ds.group.dots plan)
    (depth i) (mem : i ∈ ds.names) (v) :
    Sim (ds.eval plan depth i v) (eval (assemble ds plan) depth i (word v)) := by
  induction depth generalizing i v with
  | zero => rfl
  | succ n ih =>
    obtain ⟨code,h⟩ := total res mem
    simp only [Definitions.eval,eval,assembled,mem,↓reduceIte,h]
    exact simulate_body res mem h ih v

end Fresh.Mono
