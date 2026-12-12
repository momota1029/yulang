import Fresh.EffectFromLimit

/-! A single runtime result works for every instantiation of the
    inferred type, including when the result is still a function. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
open Yulang

def Program.Supports (p : Program) (a : Answer 0 p.size) (n : Nat) (r : Returned) :=
  ∀ {S : Type} (params : Graph 0 S) (param : Ref p.size → Layer 0 S),
    let rel := order (a.types.instantiate params param) Sum.inl
    ∃ ns, p.HasNodes rel ns ∧ Proper rel ∧ Returned.Typed ns rel ⟨a.types.output,n⟩ r

theorem Program.returns (p : Program) {a} (ok : p.infer = .ready a) :
    ∃ r, p.start = some r ∧ r.arity = p.remaining ∧ p.Supports a p.remaining r := by
  have h := p.sound ok (fun _ : Unit => .bottom) (fun _ => .bottom)
  obtain ⟨_,r,_,get,mem,_⟩ := p.start_typed h (p.limit h)
  refine ⟨r,get,mem.arity_eq,?_⟩
  intro S params param
  obtain ⟨ns,r',shape,eq,ty,properLe⟩ := p.start_typed (p.sound ok params param) (p.limit h)
  cases get.symm.trans eq
  exact ⟨ns,shape,properLe,ty⟩

namespace LetCall
variable (e : LetCall)

theorem safe {a n} (ok : e.infer = .ready (a,n)) :
    ∃ r, e.run = some r ∧ r.arity = n ∧ e.initial.Supports a n r := by
  have h := e.sound ok (fun _ : Unit => .bottom) (fun _ => .bottom)
  have fits : e.initial.args.arity ≤ e.initial.positional.length := by
    obtain ⟨_,_,initial,_⟩ := h
    exact e.initial.limit initial
  obtain ⟨_,r,_,get,_,arity⟩ := e.run_typed h fits
  refine ⟨r,get,arity,?_⟩
  intro S params param
  have typed := e.sound ok params param
  obtain ⟨ns,r',shape,eq,ty,_⟩ := e.run_typed typed fits
  cases get.symm.trans eq
  obtain ⟨_,_,⟨_,_,_,_,_,_,real,_⟩,_⟩ := typed
  exact ⟨ns,shape,proper real,ty⟩

theorem scalar_safe {a} (ok : e.infer = .ready (a,0)) :
    ∃ v, e.run = some (.scalar v) ∧
      ∀ {S : Type} (params : Graph 0 S) (param : Ref e.size → Layer 0 S),
        Holds (order (a.types.instantiate params param) Sum.inl) a.types.output v := by
  obtain ⟨r,get,arity,ty⟩ := e.safe ok
  cases r with
  | closure => contradiction
  | scalar v =>
    refine ⟨v,get,?_⟩
    intro S params param
    obtain ⟨_,_,_,mem⟩ := ty params param
    exact mem.2

theorem closure_safe {a n} (ok : e.infer = .ready (a,n+1)) :
    ∃ env x xs body, e.run = some (.closure env x xs body) ∧ xs.length = n ∧
      e.initial.Supports a (n+1) (.closure env x xs body) := by
  obtain ⟨r,get,arity,ty⟩ := e.safe ok
  cases r with
  | scalar => contradiction
  | closure env x xs body => exact ⟨env,x,xs,body,get,Nat.succ.inj arity,ty⟩

end LetCall
end Fresh.Effect.Branch.Regular.Nested.Args.Source
