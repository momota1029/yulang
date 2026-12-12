import Fresh.EffectPolySyntax

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
open Yulang
variable {k : Nat} {S : Type} {le : Order k}

abbrev Aligned (rel : Order k) :=
  Eval.Covers (fun (entry : Entry k) ret => Returned.Typed entry.nodes rel entry.slot ret)

theorem save_aligned {s e x entry r} (h : Aligned le s e)
    (mem : Returned.Typed entry.nodes le entry.slot r) :
    Aligned le (save s x entry) (save e x r) := by
  intro i t eq
  by_cases same : x = i
  · simp [save,overlay,single,same] at eq ⊢
    subst t
    exact mem
  · simp [save,overlay,single,same] at eq ⊢
    exact h _ _ eq

theorem ctx_valid {s e} (h : Aligned le s e) : Valid le (ctx s) (store e) := by
  intro i t eq
  obtain ⟨slot,hit,ty⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨entry,get,rfl⟩ := Option.map_eq_some_iff.mp hit
  split at ty
  next finished =>
    cases ty
    obtain ⟨r,found,mem⟩ := h i entry get
    cases r with
    | scalar v => exact ⟨v,by rw [store,found]; rfl,mem.2⟩
    | closure =>
      have bad := mem.1
      rw [finished] at bad
      contradiction
  next => contradiction

theorem frozen_valid (ok : Proper le) (env : Store) : Valid le (frozen env) env := by
  intro i t eq
  obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨v,e,by cases v <;> exact ok.refl _⟩

theorem frozen_base {ns : Nodes 0 k} (env : Store) : BaseScope ns (frozen env) := by
  intro i t eq
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  cases v <;> intro _ _ _ _ h <;> cases h

theorem initial_aligned (ok : Proper le) (env : Store) :
    Aligned le (initial env) (frame env) := by
  intro i entry eq
  obtain ⟨t,h,rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨v,get,mem⟩ := frozen_valid ok env i t h
  exact ⟨.scalar v,by rw [frame,get]; rfl,rfl,mem⟩

def Lambda.invoke (f : Lambda) (captured caller : Store) (args : Arguments) :
    Option Returned := do
  let (r,vs) ← args.run caller
  Returned.capture f.positional f.body r vs captured f.params

theorem Lambda.Instance.safe {f : Lambda} {Γ caller a tag args} {m : Graph 0 S}
    {v : Ref k → S} {entry env actual}
    (h : f.Instance Γ caller a tag args m v entry) (u : Unique a)
    (base : ∀ ns, BaseScope ns Γ) (cap : Source.Valid (order m v) Γ env)
    (scope : Source.Valid (order m v) caller actual) :
    ∃ ret, f.invoke env actual args = some ret ∧
      Returned.Typed entry.nodes (order m v) entry.slot ret := by
  obtain ⟨sig,act,input,z,df,atyp,sup,real,fields,applied,rfl⟩ := h
  have ok := proper real
  obtain ⟨r,vs,e,rel,each⟩ := Arguments.safe ok scope atyp sup
  have limit := df.limit u (base _) applied
  obtain ⟨ret,eq,mem⟩ := df.capture ok u fields applied rel each limit cap
  rw [Arguments.used_length atyp sup] at mem
  exact ⟨ret,by rw [invoke,e]; exact eq,mem⟩

def Uses.run (f : Lambda) (captured : Store) (e : Frame) : Uses → Option Returned
  | .result x => e x
  | .letVal x rhs b => do
    let v ← rhs.run (store e)
    b.run f captured (save e x (.scalar v))
  | .call x args b => do
    let ret ← f.invoke captured (store e) args
    b.run f captured (save e x ret)
  | .apply x fn arg b => do
    let g ← e fn
    let v ← arg.run (store e)
    let ret ← g.apply v
    b.run f captured (save e x ret)

def Block.run (e : Block) := e.body.run e.fn e.captured (frame e.captured)

theorem Uses.safe {f : Lambda} {Γ tag} {m : Graph 0 S} {v : Ref k → S} {s b a z env e}
    (h : Uses.Types f Γ tag m v s b a z) (u : Unique a)
    (ok : Proper (order m v)) (base : ∀ ns, BaseScope ns Γ)
    (cap : Source.Valid (order m v) Γ env) (aligned : Aligned (order m v) s e) :
    ∃ ret ns, b.run f env e = some ret ∧ Returned.Typed ns (order m v) z ret := by
  induction b generalizing s e with
  | result i =>
    obtain ⟨entry,hit,rfl⟩ := h
    obtain ⟨r,get,ty⟩ := aligned _ _ hit
    exact ⟨r,_,get,ty⟩
  | letVal x rhs b ih =>
    obtain ⟨t,typed,rest⟩ := h
    obtain ⟨v,eq,mem⟩ := rhs.safe ok (ctx_valid aligned) typed
    rw [run,eq]
    exact ih rest u (save_aligned (entry := plain t) (r := .scalar v) aligned ⟨rfl,mem⟩)
  | call x args b ih =>
    obtain ⟨entry,typed,rest⟩ := h
    obtain ⟨r,eq,mem⟩ := Lambda.Instance.safe typed u.split.1 base cap (ctx_valid aligned)
    rw [run,eq]
    exact ih rest u.split.2 (save_aligned (entry := entry) aligned mem)
  | apply x fn arg b ih =>
    obtain ⟨g,hit,t,typed,⟨z',n⟩,⟨left,app,eq⟩,body⟩ := h
    change n = _ at eq
    subst n
    obtain ⟨r,get,member⟩ := aligned _ _ hit
    obtain ⟨v,argEq,mem⟩ := arg.safe ok (ctx_valid aligned) typed
    obtain ⟨next,applied,nextTy⟩ := member.resume ok left app mem
    simp only [run,get,argEq,Option.bind_eq_bind,Option.bind_some,applied]
    exact ih body u (save_aligned (entry := ⟨g.nodes,_⟩) aligned nextTy)

theorem Block.run_typed (e : Block) {z n} {m : Graph 0 S} {v}
    (h : e.Typing z n m v) :
    ∃ r ns, e.run = some r ∧ Returned.Typed ns (order m v) ⟨z,n⟩ r := by
  obtain ⟨⟨_,_,real,_⟩,ty⟩ := h
  have ok := proper real
  have u : Unique (last (m := e.fn.count) (l := e.body.count e.fn) (fresh e.count)) :=
    (unique _).split.2
  exact Uses.safe ty u ok (fun _ => frozen_base _) (frozen_valid ok _) (initial_aligned ok _)

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
