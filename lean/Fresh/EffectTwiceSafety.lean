import Fresh.EffectTwiceSolver

/-! Safety of the real sequence of requests followed by the echo and
    state loops. The same answer table works for every outer resumption. -/
namespace Fresh.Effect.Twice
open Interval Payload
variable {a : Shape}

namespace Outer

def Safe (o : Outer) (j : Job a) (ans : Answer a) (v ρ) :=
  match o with
  | .state => j.Safe ans v ρ
  | .echo key arm => j.EchoSafe key arm ans v ρ

theorem safe {o : Outer} {e : Source [] a} {i v ans} (ok : o.infer e i v = some ans) :
    ∃ j : Job a, j.inputs = i ∧ e.lower = some j.program.core ∧ i.loop.infer = some j.cell ∧
      ∀ ρ, Center.Admits v ans.table ρ → o.Safe j ans v ρ := by
  cases o with
  | state => exact Source.state_safe ok
  | echo => exact Source.echo_safe ok

def relay {n} (o : Outer) (encode : Base → Nat) (x : Trace n Nat) :=
  match o with
  | .state => x
  | .echo key arm => arm.run encode id (raw key) x

def rest {n} (o : Outer) (rows : Groups n) :=
  match o with
  | .state => rows
  | .echo key _ => rows.subtract (home _) key .total

def Outputs (o : Outer) (p : Plan [] .atom) (c : Cell) (i : Inputs) (ans : Answer .atom) (v) :=
  ∀ ρ, Center.Admits v ans.table ρ → ∀ encode,
    (i.loop.run (home _) i.unit (o.relay encode p.execute) i.initial).Fits
      (c.remaining (o.rest p.rows) (home _)).Has
      (fun x => possibilities v ρ ans.result (token i.kind i.unit x.1) ∧
        Center.Le v (token i.kind i.unit x.2) (ρ ans.center))

theorem result {o : Outer} {e : Source [] .atom} {i v ans} (ok : o.infer e i v = some ans) :
    ∃ p c, e.lower = some p ∧ i.loop.infer = some c ∧ o.Outputs p c i ans v := by
  cases o with
  | state =>
    obtain ⟨p,c,low,loop,fit⟩ := Source.state_result ok
    exact ⟨p,c,low,loop,fun ρ adm _ => fit ρ adm⟩
  | echo => exact Source.echo_result ok

end Outer

namespace Batch
variable {b : Batch [] a} {i : Inputs} {h : Arm} {o : Outer} {v : Center.Declarations}
  {ans : Answer a}

theorem instances (ok : b.infer i h o v = some ans) (ρ : Substitution) (x : Named.Value) :
    RankTwo.Projects [1] ρ h.field (signature x (ρ 1)) ∧
    LetPoly.Typing v [] h.field.rhs (signature x (ρ 1)) :=
  Arm.project ((b.found ..).mp ok).1 v ρ x

theorem safe (ok : b.infer i h o v = some ans) :
    ∃ (m : Nat) (s : Steps [] a) (j : Job a),
      h = .iterate m ∧ b.resolve = some s ∧ j.inputs = b.config i ∧
      j.program.core = s.lower m ∧ i.loop.infer = some j.cell ∧
      (∀ key, Events.loop (raw key) m (s.emit m (raw key) id root Env.empty) =
        Events.lift (s.lower m).execute) ∧
      ∀ ρ, Center.Admits v ans.table ρ → o.Safe j ans v ρ := by
  obtain ⟨rank,outer⟩ := (b.found ..).mp ok
  cases h with
  | constant | escape => contradiction
  | iterate m =>
    obtain ⟨j,eq,low,loop,fit⟩ := Outer.safe outer
    obtain ⟨s,res,core⟩ := Option.map_eq_some_iff.mp ((b.erase m (b.start i)).symm.trans low)
    exact ⟨m,s,j,rfl,res,eq,core.symm,loop,s.closed m,fit⟩

/-- For the designated two-call arm, the emitted computation reduces
    to the very trace checked against the inferred union and center. -/
theorem result {b : Batch [] .atom} {ans : Answer .atom}
    (ok : b.infer i .twice o v = some ans) :
    ∃ (s : Steps [] .atom) (c : Cell), b.resolve = some s ∧ i.loop.infer = some c ∧
      (∀ key, Events.loop (raw key) 2 (s.emit 2 (raw key) id root Env.empty) =
        Events.lift (s.lower 2).execute) ∧
      o.Outputs (s.lower 2) c i ans v := by
  obtain ⟨p,c,low,loop,fit⟩ := Outer.result ((b.found ..).mp ok).2
  obtain ⟨s,res,rfl⟩ := Option.map_eq_some_iff.mp ((b.erase 2 (b.start i)).symm.trans low)
  exact ⟨s,c,res,loop,s.closed 2,fit⟩

end Batch
end Fresh.Effect.Twice
