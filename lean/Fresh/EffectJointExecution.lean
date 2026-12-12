import Fresh.EffectJointBound
import Fresh.EffectPolyLower

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
open Defaults Yulang

def Function.invoke (f : Function) (env caller : Store) (args : Arguments) : Tree Returned :=
  match args.run caller with
  | none => .fail
  | some (r,vs) => capture f.positional f.body r vs env f.params

def execute (f : Function) (env : Store) (e : Frame) : Poly.Uses → Tree Returned
  | .result i => .lift (e i)
  | .letVal x rhs b => (Tree.lift (rhs.run (store e))).bind fun v =>
      execute f env (save e x (.scalar v)) b
  | .call x args b => (f.invoke env (store e) args).bind fun ret =>
      execute f env (save e x ret) b
  | .apply x fn arg b =>
    (Tree.lift (do
      let r ← e fn
      let v ← arg.run (store e)
      r.apply v)).bind fun next => execute f env (save e x next) b

def Block.run (e : Block) := execute e.fn e.captured (Poly.frame e.captured) e.body

variable {A B S : Type} {k : Nat}

theorem invoke_safe {f : Function} {Γ caller a tag args} {m : Graph 0 S}
    {v : Ref k → S} {entry env actual}
    (h : f.erase.Instance Γ caller a tag args m v entry) (u : Unique a)
    (base : ∀ ns, BaseScope ns Γ) (cap : Valid (order m v) Γ env)
    (scope : Valid (order m v) caller actual) :
    Bounded (effectsFor (shape args) f.params)
      (Returned.Typed entry.nodes (order m v) entry.slot) (f.invoke env actual args) := by
  obtain ⟨sig,act,input,z,df,atyp,sup,real,fields,app,rfl⟩ := h
  have ok := proper real
  obtain ⟨r,vs,e,rel,each⟩ := Arguments.safe ok scope atyp sup
  have limit := df.limit u (base _) app
  have mem := capture_safe (ps := f.params) ok df u fields app rel each limit cap
  rw [Arguments.used_length atyp sup] at mem
  rw [Function.invoke,e]
  have same := shape_same atyp sup
  refine ⟨mem.weaken (fun op req => (same_effects same _ op).mp req),?_⟩
  intro ops value path
  rw [path.agrees (capture_along ..)]
  exact trace_sub same rel _

def Real (m : Graph 0 S) (v : Ref k → S) (s : Poly.Locals k) :=
  ∀ i g, s i = some g → RegularNestedModels.Realizes (layout g.nodes) m Structural.rowLe v

theorem Real.extend {m : Graph 0 S} {v : Ref k → S} {s x} {g : Poly.Entry k} (h : Real m v s)
    (real : RegularNestedModels.Realizes (layout g.nodes) m Structural.rowLe v) :
    Real m v (save s x g) := by
  intro i t eq
  by_cases same : x = i
  · simp [save,overlay,single,same] at eq
    exact eq ▸ real
  · simp [save,overlay,single,same] at eq
    exact h _ _ eq

theorem execute_safe {f : Function} {Γ tag} {m : Graph 0 S} {v : Ref k → S} {s b a z env e}
    (h : Poly.Uses.Types f.erase Γ tag m v s b a z) (u : Unique a)
    (ok : Proper (order m v)) (base : ∀ ns, BaseScope ns Γ)
    (cap : Valid (order m v) Γ env) (aligned : Poly.Aligned (order m v) s e)
    (bare : RegularNestedModels.Realizes (layout (fun _ => .var)) m Structural.rowLe v)
    (real : Real m v s) :
    Bounded (events f b) (fun ret => ∃ ns, RegularNestedModels.Realizes (layout ns) m Structural.rowLe v ∧
        Returned.Typed ns (order m v) z ret)
      (execute f env e b) := by
  induction b generalizing s e with
  | result i =>
    obtain ⟨entry,hit,rfl⟩ := h
    obtain ⟨r,get,ty⟩ := aligned _ _ hit
    rw [execute,get]
    exact Bounded.pure ⟨_,real _ _ hit,ty⟩
  | letVal x rhs b ih =>
    obtain ⟨t,typed,rest⟩ := h
    obtain ⟨v,eq,mem⟩ := rhs.safe ok (Poly.ctx_valid aligned) typed
    rw [execute,eq]
    exact ih rest u (Poly.save_aligned (entry := Poly.plain t) (r := .scalar v) aligned ⟨rfl,mem⟩)
      (real.extend bare)
  | call x args b ih =>
    obtain ⟨entry,typed,rest⟩ := h
    have firstSafe := invoke_safe typed u.split.1 base cap (Poly.ctx_valid aligned)
    have layoutOK : RegularNestedModels.Realizes (layout entry.nodes) m Structural.rowLe v := by
      obtain ⟨_,_,_,_,_,_,_,valid,_,_,rfl⟩ := typed
      exact valid
    rw [execute,events]
    exact Bounded.seq firstSafe fun r mem =>
      ih rest u.split.2 (Poly.save_aligned (entry := entry) aligned mem) (real.extend layoutOK)
  | apply x fn arg b ih =>
    obtain ⟨g,hit,t,typed,⟨z',n⟩,⟨left,app,eq⟩,body⟩ := h
    change n = _ at eq
    subst n
    obtain ⟨r,get,member⟩ := aligned _ _ hit
    obtain ⟨v,argEq,mem⟩ := arg.safe ok (Poly.ctx_valid aligned) typed
    obtain ⟨next,applied,nextTy⟩ := member.resume ok left app mem
    simp only [execute,get,argEq,Option.bind_eq_bind,Option.bind_some,applied]
    exact ih body u (Poly.save_aligned (entry := ⟨g.nodes,_⟩) aligned nextTy)
      (real.extend (real fn g hit))

theorem Block.run_typed (e : Block) {z n} {m : Graph 0 S} {v}
    (h : e.erase.Typing z n m v) :
    Bounded e.operations (fun r => ∃ ns, RegularNestedModels.Realizes (layout ns) m Structural.rowLe v ∧
        Returned.Typed ns (order m v) ⟨z,n⟩ r) e.run := by
  have bare := h.1.bare
  obtain ⟨⟨_,_,real,_⟩,ty⟩ := h
  have ok := proper real
  have u : Unique (last (m := e.erase.fn.count) (l := e.body.count e.erase.fn)
      (fresh e.erase.count)) := (unique _).split.2
  refine execute_safe ty u ok (fun _ => Poly.frozen_base _) (Poly.frozen_valid ok _)
    (Poly.initial_aligned ok _) bare ?_
  intro i entry eq
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact bare

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
