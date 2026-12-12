import Fresh.EffectRouteEval

/-! Link first, preserving pending operations. Rejection is a decision
    only after the higher-order diagram is closed. The state and echo
    constraints are still solved together for all branches. -/
namespace Fresh.Effect.Route
open Payload Interval
open Twice (Outer)
variable {h : Nat} {a : Shape}

inductive Status (h : Nat) (a : Shape) where
  | pending (sites : Diagram h Nat)
  | rejected
  | solved (answer : Answer a)

namespace Flow

def infer (x : Script h [] a) (s : Stack h Nat) (i : Inputs) (o : Outer)
    (v : Center.Declarations) : Status h a :=
  match x.link s (x.start i) with
  | none => .pending (x.route s)
  | some e =>
    match o.infer e (x.config i) v with
    | none => .rejected
    | some ans => .solved ans

def Typing (x : Script h [] a) (s : Stack h Nat) (i : Inputs) (o : Outer) (v ρ t) :=
  ∃ e, x.Expands s (x.start i) e ∧ o.Typing e (x.config i) v ρ t

theorem pending_exact (x : Script h [] a) (s i o v d) :
    x.infer s i o v = .pending d ↔ d = x.route s ∧ d.residual ≠ [] := by
  rw [show (d = x.route s ∧ d.residual ≠ []) ↔
      d = x.route s ∧ (x.route s).residual ≠ [] from and_congr_right fun eq => by rw [eq]]
  unfold infer
  rw [Ne,← ready x s (x.start i)]
  cases x.link s (x.start i) with
  | none => simp [eq_comm]
  | some e => simp; cases o.infer e (x.config i) v <;> simp

theorem solved (x : Script h [] a) (s i o v ans) :
    x.infer s i o v = .solved ans ↔
      ∃ e, x.Expands s (x.start i) e ∧ o.infer e (x.config i) v = some ans := by
  simp only [infer,← link_exact]
  cases x.link s (x.start i) with
  | none => simp
  | some e => simp; cases o.infer e (x.config i) v <;> simp

theorem principal (x : Script h [] a) (s i o v ρ t) :
    (∃ ans, x.infer s i o v = .solved ans ∧ ans.Accepts v ρ t) ↔
      x.Typing s i o v ρ t := by
  simp only [solved,Typing,← Outer.principal]
  constructor
  · rintro ⟨ans,⟨e,exp,ok⟩,adm⟩
    exact ⟨e,exp,ans,ok,adm⟩
  · rintro ⟨e,exp,ans,ok,adm⟩
    exact ⟨ans,⟨e,exp,ok⟩,adm⟩

variable {x : Script h [] a} {s : Stack h Nat} {i : Inputs} {o : Outer}
  {v : Center.Declarations} {ans : Answer a}

theorem witness (ok : x.infer s i o v = .solved ans) : ∃ ρ, Center.Admits v ans.table ρ := by
  obtain ⟨_,_,run⟩ := (x.solved ..).mp ok
  obtain ⟨j,_,found⟩ := Outer.job run
  exact j.witness found

theorem rejection (x : Script h [] a) (s i o v) :
    x.infer s i o v = .rejected ↔
      (x.route s).residual = [] ∧ ¬ ∃ ρ t, x.Typing s i o v ρ t := by
  constructor
  · intro no
    constructor
    · by_cases closed : (x.route s).residual = []
      · exact closed
      · have wait := (x.pending_exact s i o v _).mpr ⟨rfl,closed⟩
        rw [no] at wait
        contradiction
    · rintro ⟨ρ,t,ty⟩
      obtain ⟨_,ok,_⟩ := (x.principal ..).mpr ty
      rw [no] at ok
      contradiction
  · rintro ⟨closed,none⟩
    cases ok : x.infer s i o v with
    | rejected => rfl
    | pending d =>
      obtain ⟨rfl,no⟩ := (x.pending_exact ..).mp ok
      contradiction
    | solved ans =>
      obtain ⟨ρ,adm⟩ := witness ok
      exact False.elim (none ⟨ρ,ρ ans.center,(x.principal ..).mp
        ⟨ans,ok,ρ,fun _ _ => rfl,rfl,adm⟩⟩)

end Flow
end Fresh.Effect.Route
