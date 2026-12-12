import Fresh.EffectArgsDefault

namespace Fresh.Effect.Branch.Regular.Nested.Args.Eval

variable {A V S : Type} {n k : Nat}

def Represents (holds : A → V → Prop) (src : Shape A) (r : Row V) :=
  ∃ t, src.Has t ∧ ∀ i, Option.Rel holds (t i) (r i)

def Monotone (le : A → A → Prop) (holds : A → V → Prop) :=
  ∀ {a b v}, le a b → holds a v → holds b v

theorem safety {le : A → A → Prop} {holds : A → V → Prop} (up : Monotone le holds)
    {src r} (input : Represents holds src r) {Γ env}
    {bs : List (Binding A V S)} (defs : Defaults holds Γ bs)
    (typed : Pattern.Typing (bs.map Binding.param) le src)
    (ctx : Covers holds Γ env) (s : S) :
    ∃ out, (bind r bs env s).1 = some out ∧ Covers holds (scope Γ bs) out := by
  obtain ⟨t,h,runs⟩ := input
  induction bs generalizing Γ env s with
  | nil => exact ⟨_,rfl,ctx⟩
  | cons b bs ih =>
    obtain ⟨ok,ds⟩ := defs
    obtain ⟨decl,adm⟩ := typed
    obtain ⟨_,toBinder,fromDefault⟩ := decl _ (.head _)
    have head := adm _ h _ (.head _)
    have rest : Pattern.Typing (bs.map Binding.param) le src :=
      ⟨fun p m => decl p (.tail _ m),fun w f p m => adm w f p (.tail _ m)⟩
    have hit := runs b.param.label
    cases e : r b.param.label <;> rw [e] at hit
    · cases et : t b.param.label <;> rw [et] at hit head <;> try contradiction
      obtain ⟨d,f⟩ := Option.isSome_iff_exists.mp head
      rw [missing b _ _ _ _ d e f]
      exact ih ds rest (covers_extend ctx b (up (fromDefault d f) (ok d f env ctx s))) _
    · cases et : t b.param.label <;> rw [et] at hit head <;> try contradiction
      cases hit with
      | some v =>
        rw [supplied b _ _ _ _ _ e]
        exact ih ds rest (covers_extend ctx b (up toBinder (up head v))) _

/-- The actual returned scheme supplies the field checks for all
    parameter instantiations. Defaults are typed in prefix order. -/
theorem inferred {c : Site n k} {a} (ok : c.infer = .ready a)
    {i} (given : Supplies c.params c.view c.call i)
    {T : Type} (params : Graph n T) (param : Ref k → Layer n T)
    {holds : Ref k → V → Prop} (up : Monotone
      (Nested.order (a.types.instantiate params param) Sum.inl) holds)
    {r} (input : Represents holds i.src r) {Γ env} {bs : List (Binding (Ref k) V S)}
    (same : bs.map Binding.param = c.params) (defs : Defaults holds Γ bs)
    (ctx : Covers holds Γ env) (s : S) :
    ∃ out, (bind r bs env s).1 = some out ∧ Covers holds (scope Γ bs) out := by
  obtain ⟨_,arg,used,_,typed,_⟩ := c.sound ok params param
  have eq : i = arg := Stage.ready.inj
    (((prepare_exact ..).mpr given).symm.trans ((prepare_exact ..).mpr used))
  subst arg
  rw [← same] at typed
  exact safety (bs := bs) (holds := holds) (le := Nested.order (a.types.instantiate params param) Sum.inl)
    up input defs typed ctx s

end Fresh.Effect.Branch.Regular.Nested.Args.Eval
