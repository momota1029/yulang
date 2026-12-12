import Fresh.EffectOuterConstraints

/-! Infer constraints at a matched invocation. The arm is checked at
    every local type with one fixed choice of the outer parameters.
    Only the caller specializes the local variable. -/
namespace Fresh.Effect.Shallow
open Interval Payload
open Twice (Outer)

namespace Requirements
variable (loop : StateHandler) (sig : ArmScope.Signature [] .atom)
  (setting : ∀ c : Cell, c.index = 0 → sig.Setting)
  (body : Source sig.bindings .atom) (j : Nat)

def generate : Option Center.System :=
  loop.infer.bind fun c =>
  if idx : c.index = 0 then
    body.analyze.bind fun p => sig.generate (setting c idx) p j
  else none

def Uniform (v ρ) :=
  ∃ c, loop.infer = some c ∧ ∃ idx : c.index = 0,
    ∃ p, body.analyze = some p ∧ sig.Uniform (setting c idx) p j v ρ

theorem exact (v ρ) : Payload.Holds v ρ (generate loop sig setting body j) ↔
    Uniform loop sig setting body j v ρ := by
  unfold generate Uniform Payload.Holds
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨cs,⟨c,m,eq⟩,sat⟩
    split at eq
    · rename_i idx
      obtain ⟨p,arm,found⟩ := Option.bind_eq_some_iff.mp eq
      exact ⟨c,m,idx,p,arm,(ArmScope.Signature.generate_exact ..).mp ⟨cs,found,sat⟩⟩
    · contradiction
  · rintro ⟨c,m,idx,p,arm,ok⟩
    obtain ⟨cs,found,sat⟩ := (ArmScope.Signature.generate_exact ..).mpr ok
    exact ⟨cs,⟨c,m,by rw [dite_eq_left idx]; exact Option.bind_eq_some_iff.mpr ⟨p,arm,found⟩⟩,sat⟩

end Requirements

namespace Invocation
variable (x : Invocation)

def generate (i : Inputs) (o : Outer) :=
  Requirements.generate i.loop (x.signature i) (x.setting i o) x.call.body (x.localId i)

def Uniform (i : Inputs) (o : Outer) :=
  Requirements.Uniform i.loop (x.signature i) (x.setting i o) x.call.body (x.localId i)

theorem generate_exact (i o v ρ) : Payload.Holds v ρ (x.generate i o) ↔ x.Uniform i o v ρ :=
  Requirements.exact ..

def solve (i : Inputs) (o : Outer) (v : Center.Declarations) :=
  (x.generate i o).bind fun cs => o.infer (x.term i) ((x.config i).add cs) v

def Eligible (i : Inputs) (o : Outer) (v ρ t) :=
  x.Uniform i o v ρ ∧ o.Typing (x.term i) (x.config i) v ρ t

theorem solve_principal (i o v ρ t) :
    (∃ ans, x.solve i o v = some ans ∧ ans.Accepts v ρ t) ↔ x.Eligible i o v ρ t := by
  simp only [solve,Option.bind_eq_some_iff,Eligible,← generate_exact,Payload.Holds]
  constructor
  · rintro ⟨ans,⟨cs,eq,found⟩,adm⟩
    obtain ⟨sat,typed⟩ := (Outer.add_exact ..).mp ((Outer.principal ..).mp ⟨ans,found,adm⟩)
    exact ⟨⟨cs,eq,sat⟩,typed⟩
  · rintro ⟨⟨cs,eq,sat⟩,typed⟩
    obtain ⟨ans,found,adm⟩ := (Outer.principal ..).mpr ((Outer.add_exact ..).mpr ⟨sat,typed⟩)
    exact ⟨ans,⟨cs,eq,found⟩,adm⟩

theorem uniform_of_valid {i o v} (ok : x.Valid i o v) (ρ) : x.Uniform i o v ρ := by
  obtain ⟨c,m,idx,p,arm,h⟩ := ok
  exact ⟨c,m,idx,p,arm,(ArmScope.Signature.traditional _ _ _ (x.localId i) v).mp h ρ⟩

theorem prior {i o v ρ t} (ok : x.Typing i o v ρ t) : x.Eligible i o v ρ t :=
  ⟨x.uniform_of_valid ok.1 ρ,ok.2⟩

theorem solves {i o v ans} (ok : x.solve i o v = some ans) :
    ∃ ρ, Center.Admits v ans.table ρ := by
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨j,_,m⟩ := Outer.job found
  exact j.witness m

theorem fixed {i o v ans} (ok : x.solve i o v = some ans) (ρ)
    (adm : Center.Admits v ans.table ρ) : x.Eligible i o v ρ (ρ ans.center) :=
  (x.solve_principal ..).mp ⟨ans,ok,ρ,fun _ _ => rfl,rfl,adm⟩

theorem later {i o v ans} (ok : x.solve i o v = some ans) : x.localId i < ans.center := by
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨job,inputs,m⟩ := Outer.job found
  obtain ⟨q,_,prep,_,rfl⟩ := (job.infer_some ..).mp m
  unfold Job.prepare at prep
  split at prep
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp prep
    apply StateProblem.fresh
    simp [StateProblem.names,Job.make,Cell.initialized,Cell.problem,inputs,Inputs.add,config]
  · contradiction

end Invocation
end Fresh.Effect.Shallow
