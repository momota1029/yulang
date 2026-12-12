import Fresh.EffectDefaultCapture

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults

variable {S : Type}

/-- Solve once. One request tree has the right result type at every
    instantiation, including along any sequence of typed replies. -/
def Realized (p : Program) (z : Ref p.size) (n : Nat) (m : Graph 0 S)
    (v : Ref p.size → S) (r : Returned) :=
  ∃ ns, p.HasNodes (order m v) ns ∧ Proper (order m v) ∧
    Returned.Typed ns (order m v) ⟨z,n⟩ r

theorem supports {p : Program} {a : Answer 0 p.size} {n row} {t : Tree Returned}
    (h : ∀ {T : Type} (params : Graph 0 T) (param : Ref p.size → Layer 0 T),
      Tree.Safe row (Realized p a.types.output n (a.types.instantiate params param) Sum.inl) t) :
    Tree.Safe row (fun r => r.arity = n ∧ p.Supports a n r) t := by
  induction t with
  | fail => exact h (fun _ : Unit => .bottom) (fun _ => .bottom)
  | done r =>
    obtain ⟨_,_,_,typed⟩ := h (fun _ : Unit => .bottom) (fun _ => .bottom)
    exact ⟨typed.arity_eq,fun params param => h params param⟩
  | request op i k ih =>
    exact ⟨(h (fun _ : Unit => .bottom) (fun _ => .bottom)).1,
      fun x => ih x (fun params param => (h params param).2 x)⟩

namespace Call
variable (p : Call)

theorem start_typed {z} {m : Graph 0 S} {v} (h : p.erase.Typing z m v) :
    Tree.Safe p.effects (Realized p.erase z p.erase.remaining m v) p.start := by
  have fits := p.erase.limit h
  obtain ⟨sig,act,input,defn,actual,sup,real,typed,app⟩ := h
  have ok := proper real
  have ctx : Valid (order m v) empty empty := fun _ _ bad => by cases bad
  obtain ⟨r,vs,e,rel,args⟩ := Arguments.safe ok ctx actual sup
  have len := Arguments.used_length actual sup
  have safe := capture_safe (ps := p.params) ok defn (unique _) typed app rel args (by rwa [len]) ctx
  rw [len] at safe
  change p.args.run empty = some (r,vs) at e
  rw [start,e,p.effects_eq defn actual sup]
  exact safe.map fun _ mem => ⟨_,⟨sig,defn,rfl⟩,ok,mem⟩

theorem safe {a} (ok : p.infer = .ready a) :
    Tree.Safe p.effects (fun r => r.arity = p.erase.remaining ∧
      p.erase.Supports a p.erase.remaining r) p.start := by
  apply supports
  intro T params param
  exact p.start_typed (p.erase.sound ok params param)

end Call

namespace Use
variable (e : Use)

theorem run_typed {z n} {m : Graph 0 S} {v} (h : e.erase.Typing z n m v) :
    Tree.Safe e.effects (Realized e.initial.erase z n m v) e.run := by
  obtain ⟨t,ns,initial,sh,steps⟩ := h
  rw [run]
  apply (e.initial.start_typed initial).bind
  rintro r ⟨ms,shape,ok,member⟩
  have eq := e.initial.erase.nodes_unique shape sh
  subst ms
  have ctx : Aligned ns (order m v) empty empty := fun _ _ bad => by cases bad
  obtain ⟨ret,b,ty⟩ := Steps.safe ok (save_aligned ctx member) steps
  change e.body.run (save empty e.name r) = some ret at b
  rw [b]
  exact ⟨ns,sh,ok,ty⟩

theorem safe {a n} (ok : e.infer = .ready (a,n)) :
    Tree.Safe e.effects (fun r => r.arity = n ∧ e.initial.erase.Supports a n r) e.run := by
  apply supports
  intro T params param
  exact e.run_typed (e.erase.sound ok params param)

end Use

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults
