import Fresh.EffectPayloadSource

/-! Check the actual payload flows and the shared state interval in
    a single table. Its fresh name is existential in the source judgment. -/
namespace Fresh.Effect.Payload
open Interval
open Named (Term Value eval)

structure Inputs where
  loop : StateHandler
  kind : Nat → Base
  unit : Nat
  initial : Nat
  base : Center.System := []
  reserved : List Nat := []

structure Answer (a : Shape) where
  center : Nat
  table : Constraints
  result : Types symbolic a

/-- Interpret an inferred table at the original names and any proposed
    storage type. Only the freshly allocated name may change. -/
def Answer.Accepts (ans : Answer a) (v : Center.Declarations) (ρ : Substitution) (t : Value) :=
  ∃ σ, (∀ i, i ≠ ans.center → σ i = ρ i) ∧ σ ans.center = t ∧ Center.Admits v ans.table σ

structure Job (a : Shape) where
  program : Program [] a
  cell : Cell
  idx : cell.index = 0
  inputs : Inputs
  echo : Option Key := none

namespace Job
variable {a : Shape} (j : Job a)

def world : World j.program.core.sites :=
  ⟨j.cell,j.idx,home _,j.inputs.kind,j.inputs.unit,j.echo⟩

def runTypes (d : Rules) := j.program.check d j.world id (home _) Context.empty

def initial : Term := token j.inputs.kind j.inputs.unit j.inputs.initial

def make (clauses : Center.System) :=
  j.cell.initialized j.program.core j.initial (j.inputs.base ++ clauses) j.inputs.reserved

def prepare : Option StateProblem :=
  if j.cell.unary j.program.core.rows (home _) then
    Option.map j.make (j.runTypes symbolic).1
  else none

def infer (v : Center.Declarations) : Option (Answer a) :=
  j.prepare.bind fun q =>
    (q.infer v).map fun out => ⟨q.center,out,(j.runTypes symbolic).2⟩

/-- Independent ground requirements. The storage type is a value, not
    a preassigned name. No constraints or solver occur in the judgment. -/
def Typing (v : Center.Declarations) (ρ : Substitution) (t : Value) :=
  let rows := j.program.core.rows
  j.cell.unary rows (home _) = true ∧
  (j.runTypes (ground v ρ)).1 ∧ Center.Satisfies v j.inputs.base ρ ∧
  Center.Le v (j.world.ty j.inputs.initial) t ∧
  (∀ l, j.cell.Reaches rows (home _) j.cell.write l → Center.Le v (eval ρ l) t) ∧
  (∀ r, j.cell.Reaches rows (home _) j.cell.read r → Center.Le v t (eval ρ r))

theorem correspondence (v ρ) :
    Agrees (j.runTypes symbolic) (j.runTypes (ground v ρ)) :=
  j.program.exactTypes j.world id (home _) (by intro _ i; cases i)

theorem prepare_exact (v ρ t) :
    (∃ q, j.prepare = some q ∧ q.Fits v ρ t) ↔ j.Typing v ρ t := by
  have matchCond := (j.correspondence v ρ).1
  let rows := j.program.core.rows
  have bounds (cs) :
      (j.make cs).Fits v ρ t ↔
        Center.Satisfies v j.inputs.base ρ ∧ Center.Satisfies v cs ρ ∧
        Center.Le v (j.world.ty j.inputs.initial) t ∧
        (∀ l, j.cell.Reaches rows (home _) j.cell.write l → Center.Le v (eval ρ l) t) ∧
        (∀ r, j.cell.Reaches rows (home _) j.cell.read r → Center.Le v t (eval ρ r)) := by
    simp only [make,Cell.initialized,Cell.problem,StateProblem.Fits,Parameter.put,
      Parameter.merge,List.singleton_append,List.nil_append,List.forall_mem_cons,
      Center.Satisfies,List.forall_mem_append,rows,(j.cell.sides _ _ _).1,(j.cell.sides _ _ _).2,
      initial,token_eval,world,World.ty,and_assoc]
  unfold prepare Typing
  constructor
  · rintro ⟨q,h,fit⟩
    split at h
    · obtain ⟨cs,m,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨base,sat,rest⟩ := (bounds _).mp fit
      exact ⟨by assumption,matchCond.mp ⟨cs,m,sat⟩,base,rest⟩
    · contradiction
  · rintro ⟨arity,ok,base,rest⟩
    obtain ⟨cs,m,sat⟩ := matchCond.mpr ok
    exact ⟨_,by rw [ite_eq_left arity]; exact Option.map_eq_some_iff.mpr ⟨cs,m,rfl⟩,
      (bounds cs).mpr ⟨base,sat,rest⟩⟩

theorem infer_some (v ans) :
    j.infer v = some ans ↔ ∃ q out, j.prepare = some q ∧ q.infer v = some out ∧
      ans = ⟨q.center,out,(j.runTypes symbolic).2⟩ := by
  rw [infer,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨q,h,m⟩
    obtain ⟨out,ok,rfl⟩ := Option.map_eq_some_iff.mp m
    exact ⟨q,out,h,ok,rfl⟩
  · rintro ⟨q,out,h,ok,rfl⟩
    exact ⟨q,h,Option.map_eq_some_iff.mpr ⟨out,ok,rfl⟩⟩

theorem principal (v ρ t) :
    (∃ ans, j.infer v = some ans ∧ ans.Accepts v ρ t) ↔ j.Typing v ρ t := by
  rw [← j.prepare_exact]
  constructor
  · rintro ⟨ans,found,σ,agree,atCenter,adm⟩
    obtain ⟨q,out,prep,ok,rfl⟩ := (j.infer_some ..).mp found
    exact ⟨q,prep,(q.allocate_exact ..).mpr
      ⟨σ,agree,atCenter,(Center.table_exact ok σ).mp adm⟩⟩
  · rintro ⟨q,prep,fit⟩
    obtain ⟨σ,agree,atCenter,sat⟩ := (q.allocate_exact ..).mp fit
    obtain ⟨out,ok,adm⟩ := (Center.principal ..).mpr sat
    exact ⟨_,(j.infer_some ..).mpr ⟨q,out,prep,ok,rfl⟩,σ,agree,atCenter,adm⟩

theorem witness {v ans} (ok : j.infer v = some ans) :
    ∃ ρ, Center.Admits v ans.table ρ := by
  obtain ⟨q,out,_,run,rfl⟩ := (j.infer_some ..).mp ok
  obtain ⟨ρ,sat⟩ := (Center.infer_exact v q.system).mp ⟨out,run⟩
  exact ⟨ρ,(Center.table_exact run ρ).mpr sat⟩

end Job
end Fresh.Effect.Payload
