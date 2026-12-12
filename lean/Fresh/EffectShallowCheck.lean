import Fresh.EffectShallowResult

/-! The same handler is checked before specialization and again as
    part of the actual invocation. The first check keeps the operation
    variable abstract. The second propagates actual latent effects and
    constraints through every use of the payload and the continuation. -/
namespace Fresh.Effect.Shallow
open Interval Payload
open Named (Term)
open Twice (Outer)
open Scc.Constrained (after lt_after)

structure Invocation where
  call : Site
  resumed : Term
  answer : Term
  outer : List Nat := []

namespace Invocation
variable (x : Invocation)

def names (i : Inputs) := x.outer ++ x.call.make.typeNames ++ x.call.rest.typeNames ++
  x.call.body.typeNames ++ Universal.names x.resumed ++ Universal.names x.answer ++
  (StateProblem.mk ⟨[],[]⟩ i.base i.reserved).names

def localId (i : Inputs) := after (x.names i)

def config (i : Inputs) := { i with reserved := x.localId i :: x.names i }

theorem fresh (i) {j} (mem : j ∈ x.names i) : j < x.localId i := lt_after mem

theorem private_id (i) : x.localId i ∉ x.outer := by
  intro m
  exact Nat.lt_irrefl _ (x.fresh i (by simp only [names,List.mem_append]; simp [m]))

def signature (i : Inputs) : ArmScope.Signature [] .atom :=
  let t := ArmScope.Port.atom (.var (x.localId i))
  ⟨x.outer,EndoShape,EndoShape,.atom,.plain t t,.plain t t,
    .atom x.resumed,.nil,.atom x.answer⟩

def setting (i : Inputs) (o : Outer) (cell : Cell) (idx : cell.index = 0) :
    (x.signature i).Setting :=
  {world := fun n => ⟨cell,idx,home n,i.kind,i.unit,
    match o with | .state => none | .echo k _ => some k⟩}

def check (i : Inputs) (o : Outer) (v : Center.Declarations) :=
  i.loop.infer.any fun cell =>
    if idx : cell.index = 0 then
      (x.signature i).inspect (x.setting i o cell idx) x.call.body v
    else false

def Valid (i : Inputs) (o : Outer) (v) :=
  ∃ cell, i.loop.infer = some cell ∧ ∃ idx : cell.index = 0,
    ∃ arm, x.call.body.analyze = some arm ∧ (x.signature i).Valid (x.setting i o cell idx) arm v

theorem check_exact (i o v) : x.check i o v = true ↔ x.Valid i o v := by
  rw [check,Option.any_eq_true,Valid]
  apply exists_congr
  intro cell
  apply and_congr_right
  intro _
  split
  · rename_i idx
    exact (ArmScope.Signature.inspect_exact ..).trans ⟨fun ok => ⟨idx,ok⟩,fun ⟨_,ok⟩ => ok⟩
  · rename_i no
    exact iff_of_false (by decide) fun ⟨idx,_⟩ => no idx

def term (i : Inputs) :=
  source (constrain x.call x.resumed x.answer) (.var (x.localId i))

def infer (i : Inputs) (o : Outer) (v : Center.Declarations) :=
  if x.check i o v then o.infer (x.term i) (x.config i) v else none

def Typing (i : Inputs) (o : Outer) (v ρ t) :=
  x.Valid i o v ∧ o.Typing (x.term i) (x.config i) v ρ t

theorem found (i o v ans) :
    x.infer i o v = some ans ↔
      x.Valid i o v ∧ o.infer (x.term i) (x.config i) v = some ans := by
  rw [infer,← check_exact]
  cases x.check i o v <;> simp

theorem principal (i o v ρ t) :
    (∃ ans, x.infer i o v = some ans ∧ ans.Accepts v ρ t) ↔ x.Typing i o v ρ t := by
  simp only [found,Typing,← Outer.principal]
  constructor
  · rintro ⟨ans,⟨scope,ok⟩,adm⟩
    exact ⟨scope,ans,ok,adm⟩
  · rintro ⟨scope,ans,ok,adm⟩
    exact ⟨ans,⟨scope,ok⟩,adm⟩

theorem witness {i o v ans} (ok : x.infer i o v = some ans) :
    ∃ ρ, Center.Admits v ans.table ρ := by
  obtain ⟨j,_,m⟩ := Outer.job ((x.found ..).mp ok).2
  exact j.witness m

theorem rejected (i o v) : x.infer i o v = none ↔ ¬ ∃ ρ t, x.Typing i o v ρ t := by
  constructor
  · rintro no ⟨ρ,t,ty⟩
    obtain ⟨_,ok,_⟩ := (x.principal ..).mpr ty
    rw [no] at ok
    contradiction
  · intro no
    cases ok : x.infer i o v with
    | none => rfl
    | some ans =>
      obtain ⟨ρ,adm⟩ := x.witness ok
      exact False.elim (no ⟨ρ,ρ ans.center,(x.principal ..).mp
        ⟨ans,ok,ρ,fun _ _ => rfl,rfl,adm⟩⟩)

end Invocation
end Fresh.Effect.Shallow
