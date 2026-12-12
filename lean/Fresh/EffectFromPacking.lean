import Fresh.EffectFromOmission

/-! Packing a mixture of positional and named arguments into an
    explicit record expression. The order among named fields matters. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
variable {k : Nat} {le : Order k} {Γ : Context k}

def namedRow : List (Arg Term) → Record
  | [] => .empty
  | .pos _ :: xs => namedRow xs
  | .named l t :: xs => .merge (.field l t) (namedRow xs)

def namedShape : List (Arg (Ref k)) → Shape (Ref k)
  | [] => .fixed empty
  | .pos _ :: xs => namedShape xs
  | .named l a :: xs => .merge (.fixed (single l a)) (namedShape xs)

theorem named_exact (ys : List (Arg (Ref k))) (r) :
    (namedShape ys).Has r ↔ r = fields (names ys) := by
  induction ys generalizing r with
  | nil => exact Shape.fixed_exact _ _
  | cons a ys ih =>
    cases a with
    | pos => exact ih r
    | named l a =>
      change _ ↔ r = overlay (single l a) (fields (names ys))
      simp only [namedShape,Shape.Has,Shape.fixed_exact,ih]
      constructor
      · rintro ⟨_,_,rfl,rfl,e⟩; exact e
      · exact fun eq => ⟨_,_,rfl,rfl,eq⟩

theorem named_pattern (ys : List (Arg (Ref k))) (ps le) :
    Pattern.Typing ps le (namedShape ys) ↔
      Pattern.Typing ps le (.fixed (fields (names ys))) := by
  simp only [Pattern.Typing,named_exact,Shape.fixed_exact]

theorem Each.unpack {xs ys} (h : Each (ArgType le Γ) xs ys) :
    (namedRow xs).Types le Γ empty (namedShape ys) ∧
      Each (Term.Types le Γ) (positions xs) (positions ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,trivial⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨row,vs⟩ := ih h.2
      have same := h.1.1
      cases x <;> cases y <;> simp [key] at same
      · exact ⟨row,h.1.2,vs⟩
      · rename_i l _ j _
        subst j
        exact ⟨⟨_,⟨_,h.1.2,rfl⟩,_,row,rfl⟩,vs⟩

theorem repack {xs d vs} (row : (namedRow xs).Types le Γ empty d)
    (args : Each (Term.Types le Γ) (positions xs) vs) :
    ∃ ys, Each (ArgType le Γ) xs ys ∧ namedShape ys = d ∧ positions ys = vs ∧
      (names xs ≠ [] → names ys ≠ []) := by
  induction xs generalizing d vs with
  | nil =>
    cases vs with
    | nil => exact ⟨[],trivial,Eq.symm row,rfl,fun h => False.elim (h rfl)⟩
    | cons => contradiction
  | cons x xs ih =>
    cases x with
    | pos t =>
      cases vs with
      | nil => contradiction
      | cons v vs =>
        obtain ⟨ys,e,rfl,rfl,ne⟩ := ih row args.2
        exact ⟨.pos v :: ys,⟨⟨rfl,args.1⟩,e⟩,rfl,rfl,ne⟩
    | named l t =>
      obtain ⟨_,⟨a,v,rfl⟩,_,more,rfl⟩ := row
      obtain ⟨ys,e,rfl,rfl,_⟩ := ih more args
      exact ⟨.named l a :: ys,⟨⟨rfl,v⟩,e⟩,rfl,rfl,fun _ h => by contradiction⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source
