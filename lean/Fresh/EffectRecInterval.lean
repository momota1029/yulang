import Fresh.EffectRecCollect

namespace Fresh.Effect.Branch.Regular.Structural
variable {n : Nat}

def Within (lo : Ground n) (high : List (Ground n)) (b : Ground n) :=
  Subtype lo b ∧ ∀ u ∈ high, Subtype b u

def interval (cs : Bounds (Ground n)) (p : Open.Plan n) (extra) (high : List (Ground n)) :=
  ((profile n).analyze cs p extra).bind fun g =>
    (collect g ((profile n).out p)).filter fun lo => high.all (check lo)

def Admits (cs : Bounds (Ground n)) (p : Open.Plan n) (extra) (high : List (Ground n))
    (b : Ground n) :=
  (∃ s, (profile n).Typing cs p extra s ∧
    ∀ x, ((profile n).out p).read s x → (Target.bare b).demand.Allows 0 x) ∧
  ∀ u ∈ high, Subtype b u

theorem projected (cs : Bounds (Ground n)) (p : Open.Plan n) (extra b) :
    (∃ g lo, (profile n).analyze cs p extra = some g ∧
      collect g ((profile n).out p) = some lo ∧ Subtype lo b) ↔
    ∃ s, (profile n).Typing cs p extra s ∧
        ∀ x, ((profile n).out p).read s x → (Target.bare b).demand.Allows 0 x := by
  cases h : (profile n).analyze cs p extra with
  | none =>
    have no := ((profile n).rejects ..).mp h
    exact ⟨fun ⟨_,_,e,_⟩ => by contradiction,
      fun ⟨s,ok,_⟩ => False.elim (no ⟨s,ok⟩)⟩
  | some g =>
    rw [← (profile n).requires h (Target.bare b).demand 0]
    obtain ⟨rfl,_⟩ := infer_iff.mp h
    rw [run,Demand.check_exact,← collect_exact]
    exact ⟨fun ⟨_,l,e,f⟩ => by cases e; exact ⟨l,f⟩,
           fun ⟨l,f⟩ => ⟨_,l,rfl,f⟩⟩

theorem interval_exact (cs : Bounds (Ground n)) (p : Open.Plan n) (extra high b) :
    (∃ lo, interval cs p extra high = some lo ∧ Within lo high b) ↔
      Admits cs p extra high b := by
  rw [Admits,← projected]
  simp only [interval,Option.bind_eq_some_iff,Option.filter_eq_some_iff,List.all_eq_true,
    check_exact,Within]
  constructor
  · rintro ⟨lo,⟨g,h,e,_⟩,l,u⟩
    exact ⟨⟨g,lo,h,e,l⟩,u⟩
  · rintro ⟨⟨g,lo,h,e,l⟩,u⟩
    exact ⟨lo,⟨g,h,e,fun t m => .trans l (u t m)⟩,l,u⟩

theorem interval_solved {cs : Bounds (Ground n)} {p extra high lo}
    (ok : interval cs p extra high = some lo) :
    Admits cs p extra high lo := by
  apply (interval_exact ..).mp
  refine ⟨_,ok,.refl _,?_⟩
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  have u := (Option.filter_eq_some_iff.mp h).2
  exact fun t m => (check_exact ..).mp (List.all_eq_true.mp u t m)

theorem interval_rejects (cs : Bounds (Ground n)) (p : Open.Plan n) (extra high) :
    interval cs p extra high = none ↔ ¬ ∃ b, Admits cs p extra high b := by
  constructor
  · rintro e ⟨b,h⟩
    obtain ⟨lo,yes,_⟩ := (interval_exact ..).mpr h
    rw [e] at yes
    contradiction
  · intro no
    cases e : interval cs p extra high with
    | none => rfl
    | some lo => exact False.elim (no ⟨lo,interval_solved e⟩)

end Fresh.Effect.Branch.Regular.Structural
