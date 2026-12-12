import Fresh.EffectJointPrincipal

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
open Defaults Yulang
variable {A : Type} {k : Nat}

theorem safe_paths {t : Tree A} {row p q} (h : Tree.Safe row p t)
    (all : ∀ {ops v}, Path t ops v → q v) : Tree.Safe row q t := by
  induction t with
  | fail => contradiction
  | done => exact all .done
  | request o i k ih =>
    exact ⟨h.1,fun x => ih x (h.2 x) fun path => all (.ask x path)⟩

def Report.Supports (r : Report k) (value : Returned) :=
  value.arity = r.remaining ∧
    ∀ {T : Type} (params : Graph 0 T) (param : Ref k → Layer 0 T),
      ∃ ns, RegularNestedModels.Realizes (layout ns) (r.answer.types.instantiate params param)
        Structural.rowLe Sum.inl ∧
        Returned.Typed ns (order (r.answer.types.instantiate params param) Sum.inl)
        ⟨r.answer.types.output,r.remaining⟩ value

namespace Block
variable (e : Block)

theorem safe {r} (ok : e.infer = some r) : Bounded r.ops r.Supports e.run := by
  obtain ⟨hit,ops⟩ := (e.inferred _).mp ok
  have firstRun := e.run_typed (e.erase.sound hit (fun _ : Unit => .bottom) (fun _ => .bottom))
  rw [ops]
  refine ⟨safe_paths firstRun.safe ?_,firstRun.order⟩
  intro xs ret path
  obtain ⟨_,_,mem⟩ := path.post firstRun.safe
  exact ⟨mem.arity_eq,fun params param =>
    path.post (e.run_typed (e.erase.sound hit params param)).safe⟩

theorem handled {r} (ok : e.infer = some r) (hs : List Arm) :
    Bounded (residual r.ops hs) r.Supports (handleAll e.run hs) :=
  (e.safe ok).stack hs

theorem returns {r hs} (ok : e.infer = some r) (closed : residual r.ops hs = []) :
    ∃ v, handleAll e.run hs = .done v ∧ r.Supports v := by
  have h := e.handled ok hs
  rw [closed] at h
  exact h.empty

theorem scalar {r hs} (ok : e.infer = some r) (closed : residual r.ops hs = [])
    (full : r.remaining = 0) :
    ∃ v, handleAll e.run hs = .done (.scalar v) ∧
      ∀ {T : Type} (params : Graph 0 T) (param : Ref e.size → Layer 0 T),
        Holds (order (r.answer.types.instantiate params param) Sum.inl) r.answer.types.output v := by
  obtain ⟨ret,get,ar,all⟩ := e.returns ok closed
  rw [full] at ar
  cases ret with
  | closure => contradiction
  | scalar v =>
    refine ⟨v,get,?_⟩
    intro T params param
    obtain ⟨_,_,ty⟩ := all params param
    exact ty.2

end Block
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
