import Fresh.EffectFromResidual

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
open Yulang
variable {k : Nat} {le : Order k} {S : Type}

theorem Defines.capture (ok : Proper le) {xs body Γ ps a sig env r vs z}
    {input : Input (Ref k)} (h : Defines le xs body Γ ps a sig) (u : Unique a)
    (typed : Pattern.Typing sig.params le input.src)
    (applied : Applied sig.fn.nodes le sig.fn.root input.rest z)
    (related : Related le input.src r) (args : Each (Holds le) input.rest vs)
    (fits : input.rest.length ≤ xs.length) (ctx : Valid le Γ env) :
    ∃ ret, Returned.capture xs body r vs env ps = some ret ∧
      Returned.Typed sig.fn.nodes le ⟨z, xs.length - input.rest.length⟩ ret := by
  induction ps generalizing Γ env sig with
  | nil =>
    obtain ⟨t,b,rfl⟩ := h
    exact Returned.supply_safe ok ctx (curry_exact t xs a u) b applied args fits
  | cons p ps ih =>
    obtain ⟨d,f,tail,rest,rfl⟩ := h
    obtain ⟨fields,has,rel⟩ := related
    obtain ⟨decl,all⟩ := typed
    obtain ⟨v,e,b⟩ := select_safe ok ctx f (decl _ (.head _))
      (all fields has _ (.head _)) (rel p.label)
    rw [Returned.capture,e]
    exact ih (sig := tail) rest u.shifted ⟨fun _ m => decl _ (.tail _ m),
      fun w hw _ m => all w hw _ (.tail _ m)⟩ applied (extend ctx b)

theorem Arguments.used_length {Γ Δ tag act ps i} {args : Arguments}
    (h : args.Types le Γ Δ tag act) (used : Supplies ps act.view act.call i) :
    i.rest.length = args.arity := by
  have ready := (prepare_exact ..).mpr used
  rcases Arguments.ready h ps with no | ⟨j,b,n⟩
  · cases no.symm.trans ready
  · cases Stage.ready.inj (b.symm.trans ready)
    exact n

namespace Program
variable (p : Program)

abbrev remaining := p.positional.length - p.args.arity

/-- Keep the original function graph available to subsequent applications. -/
def HasNodes (rel : Order p.size) (ns : Nodes 0 p.size) :=
  ∃ sig, Defines rel p.positional p.body empty p.params (fresh p.count) sig ∧
    sig.fn.nodes = ns

theorem nodes_unique {r s ns ms} (l : p.HasNodes r ns) (h : p.HasNodes s ms) : ns = ms := by
  obtain ⟨a,t,rfl⟩ := l
  obtain ⟨b,u,rfl⟩ := h
  obtain ⟨_,e,_⟩ := (define_exact ..).mpr t
  obtain ⟨_,f,_⟩ := (define_exact ..).mpr u
  cases e.symm.trans f
  rfl

theorem start_typed {z} {m : Graph 0 S} {v}
    (h : p.Typing z m v) (fits : p.args.arity ≤ p.positional.length) :
    ∃ ns ret, p.HasNodes (order m v) ns ∧ p.start = some ret ∧
      Returned.Typed ns (order m v) ⟨z,p.remaining⟩ ret ∧ Proper (order m v) := by
  obtain ⟨sig,act,input,defn,actual,sup,real,typed,app⟩ := h
  have ok := proper real
  have ctx : Valid (order m v) empty empty := fun _ _ bad => by cases bad
  obtain ⟨r,vs,e,rel,args⟩ := Arguments.safe ok ctx actual sup
  have len := Arguments.used_length actual sup
  obtain ⟨ret,eq,member⟩ := defn.capture ok (unique _) typed app rel args (by rwa [len]) ctx
  rw [len] at member
  refine ⟨_,ret,⟨sig,defn,rfl⟩,?_,member,ok⟩
  rw [start,startAt,e]
  exact eq

theorem start_safe {a} (ok : p.infer = .ready a) (fits : p.args.arity ≤ p.positional.length)
    (params : Graph 0 S) (param : Ref p.size → Layer 0 S) :
    let rel := order (a.types.instantiate params param) Sum.inl
    ∃ ns ret, p.HasNodes rel ns ∧ p.start = some ret ∧
      Returned.Typed ns rel ⟨a.types.output,p.remaining⟩ ret ∧ ret.arity = p.remaining := by
  obtain ⟨ns,r,g,e,t,_⟩ := p.start_typed (p.sound ok params param) fits
  exact ⟨ns,r,g,e,t,t.arity_eq⟩

end Program
end Fresh.Effect.Branch.Regular.Nested.Args.Source
