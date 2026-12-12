import Fresh.EffectArgsSafety

namespace Fresh.Effect.Branch.Regular.Nested.Args
variable {A : Type} {k n : Nat}

/-- An unknown spread followed by a field forwards an optional
    demand to the spread and sends both sources to the result. -/
theorem spread_exact (slots : Nat → A) (x : Nat) (d b : A) (le : A → A → Prop) :
    (∀ r, ((Shape.unknown slots).merge (.fixed (single x d))).Has r →
      ∃ a, r x = some a ∧ le a b) ↔ le (slots x) b ∧ le d b := by
  let src := (Shape.unknown slots).merge (.fixed (single x d))
  have possible (v) : (∃ r, src.Has r ∧ r x = v) ↔ v = some d ∨ v = some (slots x) := by
    rw [← Shape.exact,Shape.default_field]
    simp
  constructor
  · intro ok
    have lower {a} (h : some a = some d ∨ some a = some (slots x)) : le a b := by
      obtain ⟨r,hr,e⟩ := (possible _).mpr h
      obtain ⟨z,k,sub⟩ := ok r hr
      cases e.symm.trans k
      exact sub
    exact ⟨lower (.inr rfl),lower (.inl rfl)⟩
  · rintro ⟨l,h⟩ r sat
    rcases (possible _).mp ⟨r,sat,rfl⟩ with e|e
    · exact ⟨_,e,h⟩
    · exact ⟨_,e,l⟩

theorem forward (x : Nat) (a : A) (r : Row A) (le : A → A → Prop)
    (ps : Pattern A) :
    Pattern.Admits ps le (overlay (single x a) r) ↔
      (∀ p ∈ ps, p.label = x → le a p.input) ∧
      Pattern.Admits (ps.filter fun p => decide (p.label ≠ x)) le r := by
  constructor
  · intro ok
    constructor
    · intro p h e
      have s := ok p h
      simpa [overlay,single,e,Param.Accepts] using s
    · intro p h
      obtain ⟨mem,ne⟩ := List.mem_filter.mp h
      simpa [overlay,single,Ne.symm (of_decide_eq_true ne)] using ok p mem
  · rintro ⟨l,right⟩ p h
    by_cases eq : p.label = x
    · simpa [overlay,single,eq,Param.Accepts] using l p h eq
    · simpa [overlay,single,Ne.symm eq] using
        right p (List.mem_filter.mpr ⟨h,decide_eq_true eq⟩)

namespace Site

theorem same_input (body : Problem n k) (ps view) (left right : Call (Ref k))
    (ok : prepare ps view left = prepare ps view right) :
    (Site.mk body ps view left).infer = (Site.mk body ps view right).infer := by
  simp only [infer,compile,ok]

theorem omitted (body : Problem n k) (ps : Pattern (Ref k)) (view a xs z)
    (opt : Pattern.optional ps = true) (plain : view a = View.other)
    (blank : view z = View.record (.fixed empty)) :
    (Site.mk body ps view (.c ((a :: xs).map Arg.pos))).infer =
      (Site.mk body ps view (.c ((z :: a :: xs).map Arg.pos))).infer := by
  apply same_input
  rw [by_position,by_position,plain,blank]
  simp [opt]

theorem packed (body : Problem n k) (ps : Pattern (Ref k)) (view xs z)
    (nonempty : names xs ≠ [])
    (record : view z = View.record (.fixed (fields (names xs)))) :
    (Site.mk body ps view (.c xs)).infer =
      (Site.mk body ps view (.direct (z :: positions xs))).infer := by
  apply same_input
  rw [named _ _ _ nonempty,prepare,takeRecord,record]

end Site
end Fresh.Effect.Branch.Regular.Nested.Args
