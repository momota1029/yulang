import Fresh.EffectFromActuals

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
variable {k : Nat} {le : Order k}

def bindArgs (env : Store) : List Nat → List Value → Option Store
  | [], [] => some env
  | x :: xs, v :: vs => bindArgs (set env x v) xs vs
  | _, _ => none

theorem positional_safe (ok : Proper le) {Γ env ns t xs a f us vs z}
    (ctx : Valid le Γ env) (shape : Spine ns t xs a f) (app : Applied ns le f us z)
    (args : Each (Holds le) us vs) (full : us.length = xs.length) :
    z = t ∧ ∃ out, bindArgs env xs vs = some out ∧ Valid le (locals Γ xs a) out := by
  induction xs generalizing Γ env f us vs with
  | nil =>
    cases us with
    | cons => contradiction
    | nil =>
      cases vs with
      | cons => contradiction
      | nil =>
        cases app
        exact ⟨shape,_,rfl,ctx⟩
  | cons x xs ih =>
    obtain ⟨b,node,more⟩ := shape
    cases us with
    | nil => contradiction
    | cons y us =>
      cases vs with
      | nil => contradiction
      | cons v vs =>
        cases app with
        | step edge sub next =>
          cases node.symm.trans edge
          exact ih (extend (x := x) ctx (ok.up sub args.1)) more next args.2 (Nat.succ.inj full)

def select (env r : Store) (p : Decl) :=
  match r p.label with
  | some v => some v
  | none => p.fallback.bind (Term.run env)

theorem select_safe (ok : Proper le) {Γ env r} {p : Decl} {pair val field}
    (ctx : Valid le Γ env) (typed : Option.Rel (Term.Types le Γ) p.fallback val)
    (decl : (p.param pair val).Decl le) (accept : (p.param pair val).Accepts le field)
    (hit : Option.Rel (Holds le) field (r p.label)) :
    ∃ v, select env r p = some v ∧ Holds le (addr (pair true)) v := by
  cases e : r p.label <;> rw [e] at hit
  · cases hit
    have present : val.isSome = true := accept
    obtain ⟨t,rfl⟩ := Option.isSome_iff_exists.mp present
    cases ep : p.fallback <;> rw [ep] at typed
    · cases typed
    · cases typed with
      | some h =>
        obtain ⟨v,run,mem⟩ := Term.safe ok _ ctx h
        exact ⟨v,by simp [select,e,ep,run],ok.up (decl.2.2 _ rfl) mem⟩
  · cases hit with
    | some h => exact ⟨_,by simp [select,e],ok.up decl.2.1 (ok.up accept h)⟩

def applyFn (xs : List Nat) (body : Term) (r : Store) (vs : List Value) (env : Store) :
    List Decl → Option Value
  | [] => (bindArgs env xs vs).bind fun scope => body.run scope
  | p :: ps => (select env r p).bind fun v => applyFn xs body r vs (set env p.name v) ps

theorem Defines.safe (ok : Proper le) {xs body Γ ps a sig env r vs z} {input : Input (Ref k)}
    (h : Defines le xs body Γ ps a sig) (u : Unique a)
    (typed : Pattern.Typing sig.params le input.src)
    (applied : Applied sig.fn.nodes le sig.fn.root input.rest z)
    (related : Related le input.src r) (args : Each (Holds le) input.rest vs)
    (full : input.rest.length = xs.length) (ctx : Valid le Γ env) :
    ∃ v, applyFn xs body r vs env ps = some v ∧ Holds le z v := by
  induction ps generalizing Γ env sig with
  | nil =>
    obtain ⟨t,b,rfl⟩ := h
    obtain ⟨rfl,out,e,valid⟩ := positional_safe ok ctx (curry_exact t xs a u) applied args full
    rw [applyFn,e]
    exact body.safe ok valid b
  | cons p ps ih =>
    obtain ⟨d,f,tail,rest,rfl⟩ := h
    obtain ⟨fields,has,rel⟩ := related
    obtain ⟨decl,admitAll⟩ := typed
    obtain ⟨v,e,b⟩ := select_safe ok ctx f (decl _ (.head _))
      (admitAll fields has _ (.head _)) (rel p.label)
    rw [applyFn,e]
    exact ih rest u.shifted ⟨fun _ m => decl _ (.tail _ m),
      fun w hw _ m => admitAll w hw _ (.tail _ m)⟩ applied (extend ctx b)

end Fresh.Effect.Branch.Regular.Nested.Args.Source
