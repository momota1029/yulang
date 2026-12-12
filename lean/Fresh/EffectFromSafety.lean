import Fresh.EffectFromBinding

/-! No oracle for evaluating defaults or interpreting fields is needed
    in the fully applied, pure fragment. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
open Yulang
variable {k : Nat} {S : Type}

namespace Program
variable (p : Program)

def runAt (env : Store) : Option Value := do
  let (r,vs) ← p.args.run env
  applyFn p.positional p.body r vs env p.params

abbrev run := p.runAt empty

theorem safeAt {Γ : Context k} {a tag z env} {m : Graph 0 S} {v}
    (ty : p.TypesAt Γ a tag z m v) (u : Unique a) (ctx : Valid (order m v) Γ env)
    (full : p.args.arity = p.positional.length) :
    ∃ value, p.runAt env = some value ∧ Holds (order m v) z value := by
  obtain ⟨sig,act,input,defn,actual,sup,real,typed,app⟩ := ty
  have ok := proper real
  obtain ⟨r,vs,e,rel,args⟩ := Arguments.safe ok ctx actual sup
  have ready := (prepare_exact ..).mpr sup
  have len : input.rest.length = p.positional.length := by
    rcases Arguments.ready actual sig.params with no | ⟨i,h,n⟩
    · cases no.symm.trans ready
    · cases Stage.ready.inj (h.symm.trans ready)
      exact n.trans full
  rw [runAt,e]
  exact defn.safe ok u typed app rel args len ctx

theorem safe {a} (h : p.infer = .ready a) (full : p.args.arity = p.positional.length)
    (params : Graph 0 S) (param : Ref p.size → Layer 0 S) :
    ∃ value, p.run = some value ∧
      Holds (order (a.types.instantiate params param) Sum.inl) a.types.output value :=
  p.safeAt (p.sound h params param) (unique _) (fun _ _ bad => by cases bad) full

end Program

namespace Chain

def Full : Chain → Prop
  | .result p => p.args.arity = p.positional.length
  | .bind _ p b => p.args.arity = p.positional.length ∧ b.Full

def runAt (env : Store) : Chain → Option Value
  | .result p => p.runAt env
  | .bind x p b => (p.runAt env).bind fun value => b.runAt (set env x value)

variable (e : Chain)
abbrev run := e.runAt empty

theorem safeAt {Γ : Context k} {a tag z env} {m : Graph 0 S} {v}
    (ty : e.Types m v Γ tag a z) (u : Unique a) (ctx : Valid (order m v) Γ env)
    (full : e.Full) :
    ∃ value, e.runAt env = some value ∧ Holds (order m v) z value := by
  induction e generalizing Γ env with
  | result p => exact p.safeAt ty u ctx full
  | bind x p b ih =>
    obtain ⟨t,left,right⟩ := ty
    obtain ⟨value,eq,typed⟩ := p.safeAt left u.split.1 ctx full.1
    rw [runAt,eq]
    exact ih right u.split.2 (extend ctx typed) full.2

theorem safe {a} (ok : e.infer = .ready a) (full : e.Full)
    (params : Graph 0 S) (param : Ref e.size → Layer 0 S) :
    ∃ value, e.run = some value ∧
      Holds (order (a.types.instantiate params param) Sum.inl) a.types.output value :=
  e.safeAt (e.sound ok params param) (unique _) (fun _ _ bad => by cases bad) full

end Chain
end Fresh.Effect.Branch.Regular.Nested.Args.Source
