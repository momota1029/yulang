import Fresh.EffectFromClosure

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
variable {k : Nat} {ns : Nodes 0 k} {le : Order k}

/-- The static binding retains the residual node and the number of
    positionals remaining on this particular function. -/
structure Slot (k : Nat) where
  ty : Ref k
  left : Nat

namespace Returned

/-- A closure carries a well-typed environment and a body which
    expects precisely the arrows rooted at its residual node. -/
def Typed (ns : Nodes 0 k) (le : Order k) (s : Slot k) : Returned → Prop
  | .scalar v => s.left = 0 ∧ Holds le s.ty v
  | .closure env x xs body =>
    s.left = xs.length + 1 ∧ ∃ Γ t, ∃ a : Slots k (xs.length + 1),
      Valid le Γ env ∧ Spine ns t (x :: xs) a s.ty ∧
        body.Types le (locals Γ (x :: xs) a) t

theorem Typed.arity_eq {s : Slot k} {r} (h : Typed ns le s r) :
    r.arity = s.left := by
  cases r <;> exact h.1.symm

theorem supply_safe (ok : Proper le) {Γ env t xs a f us vs z body}
    (ctx : Valid le Γ env) (shape : Spine ns t xs a f)
    (b : Term.Types le (locals Γ xs a) body t) (app : Applied ns le f us z)
    (args : Each (Holds le) us vs) (fits : us.length ≤ xs.length) :
    ∃ r, supply body env xs vs = some r ∧ Typed ns le ⟨z,xs.length - us.length⟩ r := by
  induction xs generalizing Γ env f us vs with
  | nil =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero fits)
    subst us
    cases vs with
    | cons => contradiction
    | nil =>
      cases app
      change z = t at shape
      subst z
      obtain ⟨v,e,h⟩ := body.safe ok ctx b
      exact ⟨.scalar v,by rw [supply,e]; rfl,rfl,h⟩
  | cons x xs ih =>
    cases us with
    | nil =>
      cases vs with
      | cons => contradiction
      | nil =>
        cases app
        exact ⟨.closure env x xs body,rfl,rfl,Γ,t,a,ctx,shape,b⟩
    | cons y us =>
      cases vs with
      | nil => contradiction
      | cons v vs =>
        obtain ⟨_,node,tail⟩ := shape
        cases app with
        | step edge sub next =>
          cases node.symm.trans edge
          rw [List.length_cons,List.length_cons,Nat.succ_sub_succ_eq_sub]
          exact ih (extend (x := x) ctx (ok.up sub args.1)) tail b next args.2
            (Nat.le_of_succ_le_succ fits)

theorem Typed.resume (ok : Proper le) {s : Slot k} {r u v z}
    (h : Typed ns le s r) (openFn : 0 < s.left) (app : Applied ns le s.ty [u] z)
    (arg : Holds le u v) :
    ∃ next, r.apply v = some next ∧ Typed ns le ⟨z,s.left - 1⟩ next := by
  cases r with
  | scalar => exact False.elim ((Nat.ne_of_gt openFn) h.1)
  | closure env x xs body =>
    obtain ⟨left,Γ,t,a,ctx,shape,b⟩ := h
    rw [left]
    exact supply_safe ok ctx shape b app (vs := [v]) ⟨arg,trivial⟩ (Nat.succ_pos _)

end Returned
end Fresh.Effect.Branch.Regular.Nested.Args.Source
