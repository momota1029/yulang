import Fresh.IntervalMethodTerminal
import Fresh.IntervalSpecialize

/-!
Checking one proposed specialization of the saved unary scheme.
Field typing and the list of applicable implementation identities
are inputs. There is no second method lookup at the use site.
-/
namespace Fresh.Interval.Method
open Named (Value)

structure Evidence where
  visible : Nat → Value → List Nat
  field : Value → String → Option Value

structure Answer where
  out : Value
  impl : Option Nat
  deriving Repr

/-- For a direct member, u is already the result of the linked call.
    For a deferred requirement it is the type of the receiver. -/
def Evidence.resolve (ev : Evidence) (u : Value) : Action → Option Answer
  | .member _ => some ⟨u,none⟩
  | .role i b => (Qualified.unique (ev.visible i u)).map fun j => ⟨.atom b,some j⟩
  | .field k => (ev.field u k).map fun v => ⟨v,none⟩

def Evidence.Supports (ev : Evidence) (u : Value) (a : Action) (r : Answer) : Prop :=
  match a with
  | .member _ => r = ⟨u,none⟩
  | .role i b => ∃ j, Qualified.Only (ev.visible i u) j ∧ r = ⟨.atom b,some j⟩
  | .field k => ev.field u k = some r.out ∧ r.impl = none

theorem Evidence.resolve_exact (ev : Evidence) (u a r) :
    ev.resolve u a = some r ↔ ev.Supports u a r := by
  cases r
  cases a <;> simp [resolve,Supports,Option.map_eq_some_iff,Qualified.unique_exact]
  all_goals simp [eq_comm]
  exact ⟨by rintro ⟨_,h,rfl,rfl⟩; exact ⟨h,rfl⟩, fun h => ⟨_,h.1,rfl,h.2⟩⟩

def Frozen.run (x : Frozen) (d : Center.Declarations) (ev : Evidence)
    (ρ : Named.Env) (arg u : Value) : Option Answer :=
  if LetPoly.admits x.code.scheme d ρ (.arr arg u)
  then ev.resolve u x.action else none

theorem Frozen.run_exact (x : Frozen) (d ev ρ arg u r) :
    x.run d ev ρ arg u = some r ↔
      LetPoly.Offers x.code.scheme d ρ (.arr arg u) ∧ ev.Supports u x.action r := by
  rw [run,← LetPoly.admits_exact,← Evidence.resolve_exact]
  split <;> simp_all

theorem Frozen.missing_impl {x : Frozen} {ev : Evidence} {i b u}
    (role : x.action = .role i b) (bad : Qualified.unique (ev.visible i u) = none)
    (d ρ arg) : x.run d ev ρ arg u = none := by
  simp [run,role,Evidence.resolve,bad]

theorem Query.terminal_exact (q : Query) (ev a ρ arg u r) :
    (∃ x, q.freeze = some x ∧ x.action = a ∧
      x.run q.group.variance ev ρ arg u = some r) ↔
    q.Selected a ∧ (q.program a).Instance (q.binding a) ρ (.arr arg u) ∧
      ev.Supports u a r := by
  rw [← and_assoc,← Query.principal]
  constructor
  · rintro ⟨x,h,rfl,run⟩
    obtain ⟨o,s⟩ := (Frozen.run_exact _ _ _ _ _ _ _).mp run
    exact ⟨⟨x,h,rfl,o⟩,s⟩
  · rintro ⟨⟨x,h,rfl,o⟩,s⟩
    have run := (Frozen.run_exact _ _ _ _ _ _ _).mpr ⟨o,s⟩
    exact ⟨x,h,rfl,run⟩

theorem Query.member_installed {q : Query} {x m} (ok : q.freeze = some x)
    (act : x.action = .member m) :
    (q.site,m) ∈ x.code.plan ∧ (q.caller,m.target) ∈ q.linked.dependencies := by
  obtain ⟨pick,run⟩ := (Query.freeze_exact _ _).mp ok
  rw [act] at pick run
  change q.linked.infer _ = _ at run
  have mem := ((Block.export_data run).1 q.site m).mpr ⟨List.mem_cons_self,pick⟩
  exact ⟨mem,(Block.installed run mem).2⟩

end Fresh.Interval.Method
