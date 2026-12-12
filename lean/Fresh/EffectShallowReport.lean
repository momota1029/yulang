import Fresh.EffectShallowRows

/-! Return the open constraint table and its executable row summary.
    The original code is kept so the reported row and actual trace have
    exactly the same origin coordinates. -/
namespace Fresh.Effect.Shallow
open Interval Payload
open Twice (Outer)

structure Report where
  solution : Answer .atom
  code : Binary
  cell : Cell

namespace Report
variable (out : Report)

def effects := out.code.effects id (home _)

def remaining (o : Outer) := out.cell.remaining (o.rest out.effects) (home _)

theorem remaining_exact (o : Outer) (m) :
    (out.remaining o).Has m ↔
      out.effects.Has m ∧
      (match o with
       | .state => True
       | .echo key _ => m ≠ origin (home _).zone key) ∧
      m ≠ origin (home _).zone out.cell.write ∧ m ≠ origin (home _).zone out.cell.read := by
  cases o <;> simp [remaining,Cell.remaining,Outer.rest,Groups.subtract_exact,residual,
    Pattern.covers,and_assoc]

end Report

namespace Query
variable (q : Query)

def infer (i : Inputs) (o : Outer) (v : Center.Declarations) : Option Report :=
  (q.solve i o v).bind fun ans => (build q.call).bind fun p =>
    i.loop.infer.map fun c => ⟨ans,p,c⟩

theorem found (i o v out) :
    q.infer i o v = some out ↔ q.solve i o v = some out.solution ∧
      build q.call = some out.code ∧ i.loop.infer = some out.cell := by
  cases out
  simp only [infer,Option.bind_eq_some_iff,Option.map_eq_some_iff,Report.mk.injEq]
  constructor
  · rintro ⟨_,ok,_,p,_,c,rfl,rfl,rfl⟩
    exact ⟨ok,p,c⟩
  · exact fun ⟨ok,p,c⟩ => ⟨_,ok,_,p,_,c,rfl,rfl,rfl⟩

theorem compiled {i o v ans} (ok : q.solve i o v = some ans) :
    ∃ p c, q.infer i o v = some ⟨ans,p,c⟩ := by
  obtain ⟨_,_,outer⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,c,low,m,_⟩ := Invocation.outer_result outer
  exact ⟨p,c,(q.found ..).mpr ⟨ok,low,m⟩⟩

theorem infer_principal (i o v ρ r a t) :
    (∃ out, q.infer i o v = some out ∧ q.Describes i out.solution v ρ r a t) ↔
      q.Typing i o v ρ r a t := by
  rw [← q.principal]
  constructor
  · rintro ⟨out,ok,desc⟩
    exact ⟨_,((q.found ..).mp ok).1,desc⟩
  · rintro ⟨ans,ok,desc⟩
    obtain ⟨p,c,m⟩ := q.compiled ok
    exact ⟨_,m,desc⟩

theorem witness {i o v out} (ok : q.infer i o v = some out) :
    ∃ ρ, Center.Admits v out.solution.table ρ :=
  (q.fill i).solves ((q.found ..).mp ok).1

theorem rejected (i o v) : q.infer i o v = none ↔ ¬ ∃ ρ r a t, q.Typing i o v ρ r a t := by
  constructor
  · rintro no ⟨ρ,r,a,t,h⟩
    obtain ⟨out,ok,_⟩ := (q.infer_principal ..).mpr h
    rw [no] at ok
    contradiction
  · intro no
    cases ok : q.infer i o v with
    | none => rfl
    | some out =>
      obtain ⟨ρ,adm⟩ := q.witness ok
      exact False.elim (no ⟨ρ,_,_,_,(q.infer_principal ..).mp
        ⟨out,ok,ρ,fun _ _ _ => rfl,rfl,rfl,rfl,adm⟩⟩)

theorem later {i o v out} (ok : q.infer i o v = some out) :
    q.localId i < out.solution.center := (q.fill i).later ((q.found ..).mp ok).1

end Query
end Fresh.Effect.Shallow
