import Fresh.EffectFromContinue

/-! Let-bind the initial call and solve its constraints together with
    the constraints from all subsequent applications of the result. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source

structure LetCall where
  name : Nat
  initial : Program
  body : Steps

namespace LetCall
variable (e : LetCall) {S : Type}

abbrev size := e.initial.size

def run : Option Returned := do
  let r ← e.initial.start
  e.body.run (save empty e.name r)

def scope (t : Ref e.size) : Scope e.size :=
  save empty e.name ⟨t,e.initial.remaining⟩

def lower : Stage (Problem 0 e.size × Nat) :=
  (e.initial.compileAt empty (fresh e.initial.count) (token e.initial.count)).bind fun q =>
    e.body.compile q (e.scope q.focus)

def Typing (z : Ref e.size) (n : Nat) (m : Graph 0 S) (v : Ref e.size → S) :=
  ∃ t ns, e.initial.Typing t m v ∧ e.initial.HasNodes (order m v) ns ∧
    e.body.Types ns (order m v) (e.scope t) ⟨z,n⟩

theorem lower_exact (z n s) (m : Graph 0 S) (v) :
    (∃ out, e.lower = .ready (out,n) ∧ out.focus = z ∧ out.Models s m v) ↔
      e.Typing z n m v := by
  constructor
  · rintro ⟨out,eq,rfl,model⟩
    obtain ⟨q,ok,gen⟩ := (Stage.bound ..).mp eq
    obtain ⟨orig,steps⟩ := (e.body.compile_exact ..).mp ⟨out,gen,rfl,model⟩
    have initial : e.initial.Typing q.focus m v :=
      (e.initial.compileAt_exact ..).mp ⟨q,ok,rfl,orig⟩
    refine ⟨q.focus,q.nodes,initial,?_,steps⟩
    obtain ⟨sig,_,_,df,_⟩ := initial
    exact ⟨sig,df,e.initial.nodes_unique ⟨sig,df,rfl⟩ (e.initial.compiled_nodes ok)⟩
  · rintro ⟨t,ns,initial,sh,steps⟩
    obtain ⟨q,ok,rfl,orig⟩ := (e.initial.compileAt_exact _ _ _ _ s _ _).mpr initial
    have eq := e.initial.nodes_unique sh (e.initial.compiled_nodes ok)
    subst ns
    obtain ⟨out,gen,rfl,model⟩ := (e.body.compile_exact ..).mpr ⟨orig,steps⟩
    exact ⟨out,(Stage.bound ..).mpr ⟨q,ok,gen⟩,rfl,model⟩

theorem run_typed {z n} {m : Graph 0 S} {v}
    (h : e.Typing z n m v) (fits : e.initial.args.arity ≤ e.initial.positional.length) :
    ∃ ns r, e.initial.HasNodes (order m v) ns ∧ e.run = some r ∧
      Returned.Typed ns (order m v) ⟨z,n⟩ r ∧ r.arity = n := by
  obtain ⟨t,ns,initial,sh,steps⟩ := h
  obtain ⟨ms,ret,shape,get,member,ok⟩ := e.initial.start_typed initial fits
  have eq := e.initial.nodes_unique shape sh
  subst ms
  have ctx : Aligned ns (order m v) empty empty := fun _ _ bad => by cases bad
  obtain ⟨r,b,ty⟩ := Steps.safe ok (save_aligned ctx member) steps
  exact ⟨ns,r,sh,by rw [run,get]; exact b,ty,ty.arity_eq⟩

end LetCall
end Fresh.Effect.Branch.Regular.Nested.Args.Source
