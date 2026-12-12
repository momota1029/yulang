import Fresh.EffectFromSpreads

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
variable {k : Nat} {le : Order k}

def values (env : Store) : List Term → Option (List Value)
  | [] => some []
  | x :: xs => do
    let v ← x.run env
    let vs ← values env xs
    return v :: vs

def collect (env : Store) : List (Arg Term) → Option (Store × List Value)
  | [] => some (empty,[])
  | a :: xs => do
    let v ← a.value.run env
    let (row,vs) ← collect env xs
    match a with
    | .named x _ => return (overlay (single x v) row,vs)
    | .pos _ => return (row,v :: vs)

theorem values_safe (ok : Proper le) {Γ env} (ctx : Valid le Γ env)
    {xs ts} (h : Each (Term.Types le Γ) xs ts) :
    ∃ vs, values env xs = some vs ∧ Each (Holds le) ts vs := by
  induction xs generalizing ts with
  | nil =>
    cases ts with
    | nil => exact ⟨[],rfl,trivial⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ts with
    | nil => contradiction
    | cons a ts =>
      obtain ⟨v,e,p⟩ := x.safe ok ctx h.1
      obtain ⟨vs,f,q⟩ := ih h.2
      exact ⟨v :: vs,by simp [values,e,f],p,q⟩

theorem collect_safe (ok : Proper le) {Γ env} (ctx : Valid le Γ env)
    {xs ts} (h : Each (ArgType le Γ) xs ts) :
    ∃ r vs, collect env xs = some (r,vs) ∧
      (∀ i, Option.Rel (Holds le) (fields (names ts) i) (r i)) ∧
      Each (Holds le) (positions ts) vs := by
  induction xs generalizing ts with
  | nil =>
    cases ts with
    | nil => exact ⟨empty,[],rfl,fun _ => .none,trivial⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ts with
    | nil => contradiction
    | cons a ts =>
      obtain ⟨v,e,p⟩ := x.value.safe ok ctx h.1.2
      obtain ⟨r,vs,f,u,q⟩ := ih h.2
      have same := h.1.1
      cases x <;> cases a <;> simp [key] at same
      · exact ⟨r,v :: vs,by simp only [collect,e,f]; rfl,u,p,q⟩
      · rename_i l _ j _
        subst j
        refine ⟨overlay (single l v) r,vs,?_,?_,q⟩
        · simp only [collect,e,f]; rfl
        · exact overlay_rel (single_rel (x := l) p) u

theorem ordinary_supplies {ps : Pattern (Ref k)} {xs i}
    (ok : Supplies ps (fun _ => .other) (.c xs) i) :
    xs ≠ [] ∧ i = ⟨.fixed (fields (names xs)),positions xs⟩ := by
  have h := (prepare_exact ..).mpr ok
  by_cases namesKnown : names xs = []
  · have eq := all_pos xs namesKnown
    generalize e : positions xs = ys at eq ⊢
    rw [namesKnown]
    rw [eq] at h
    cases ys with
    | nil => contradiction
    | cons a ys =>
      rw [by_position] at h
      cases o : Pattern.optional ps <;> simp [o] at h
      exact ⟨by simp [eq],h.symm⟩
  · exact ⟨fun e => namesKnown (by rw [e]; rfl),
      Stage.ready.inj (h.symm.trans (named _ _ _ namesKnown))⟩

def Arguments.run (env : Store) : Arguments → Option (Store × List Value)
  | .ordinary (.c []) | .ordinary (.direct _) => none
  | .ordinary (.c (a :: xs)) => collect env (a :: xs)
  | .explicit r xs _ => do
    let row ← r.run env empty
    let rest ← values env xs
    return (row,rest)

theorem Arguments.safe (ok : Proper le) {Γ env} (ctx : Valid le Γ env)
    {args : Arguments} {tag a ps input} (t : args.Types le Γ empty tag a)
    (used : Supplies ps a.view a.call input) :
    ∃ r vs, args.run env = some (r,vs) ∧ Related le input.src r ∧
      Each (Holds le) input.rest vs := by
  cases args with
  | ordinary call =>
    cases call with
    | direct =>
      obtain ⟨ys,_,rfl⟩ := t
      have h := (prepare_exact ..).mpr used
      cases ys <;> contradiction
    | c xs =>
      obtain ⟨ys,e,rfl⟩ := t
      obtain ⟨ne,rfl⟩ := ordinary_supplies used
      obtain ⟨r,vs,f,u,q⟩ := collect_safe ok ctx e
      cases xs with
      | nil => cases ys <;> contradiction
      | cons => exact ⟨r,vs,f,fixed_rel u,q⟩
  | explicit row xs direct =>
    obtain ⟨d,h,ys,g,rfl⟩ := t
    have eq := (prepare_exact ..).mpr used
    have same : input = ⟨d,ys⟩ := by
      cases direct with
      | true => simpa [written,prepare,takeRecord,eq_comm] using eq
      | false =>
        simp only [written,Bool.false_eq_true,↓reduceIte,by_position] at eq
        exact (Stage.ready.inj eq).symm
    subst input
    obtain ⟨r,e,hr⟩ := row.safe ok ctx (rows := empty) (fun _ _ bad => by cases bad) h
    obtain ⟨vs,f,hv⟩ := values_safe ok ctx g
    exact ⟨r,vs,by simp only [run,e,f]; rfl,hr,hv⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source
