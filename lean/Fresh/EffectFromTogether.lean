import Fresh.EffectFromChain

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain
variable {k : Nat} {S : Type}

theorem exact (e : Chain) (Γ : Context k) (tag a) (u : Unique a)
    (z s) (m : Graph 0 S) (v) :
    (∃ q, e.compile Γ tag a = .ready q ∧ q.focus = z ∧ q.Models s m v) ↔
      e.Types m v Γ tag a z := by
  induction e generalizing Γ with
  | result p => exact p.compileAt_exact Γ a tag z s m v
  | bind x p b ih =>
    rw [Types]
    have uniq : Unique (a : Slots k (p.count + b.count)) := u
    obtain ⟨ul,ur⟩ := uniq.split
    constructor
    · rintro ⟨q,h,rfl,sat⟩
      rw [compile,Stage.bound] at h
      obtain ⟨l,lhs,next⟩ := h
      obtain ⟨r,rhs,eq⟩ := (Stage.bound ..).mp next
      cases eq
      have sep := apart uniq (p.owned _ _ _ lhs) (b.owned rhs)
      obtain ⟨left,right⟩ := (combined sep _ _ _).mp sat
      exact ⟨l.focus,(p.compileAt_exact ..).mp ⟨l,lhs,rfl,left⟩,
        (ih _ _ ur).mp ⟨r,rhs,rfl,right⟩⟩
    · rintro ⟨t,f,g⟩
      obtain ⟨l,lhs,rfl,left⟩ := (p.compileAt_exact Γ _ tag t s m v).mpr f
      obtain ⟨r,rhs,rfl,right⟩ := (ih _ _ ur).mpr g
      have sep := apart uniq (p.owned _ _ _ lhs) (b.owned rhs)
      exact ⟨combine l r,by simp only [compile,lhs,Stage.bind,rhs],rfl,
        (combined sep _ _ _).mpr ⟨left,right⟩⟩

theorem no_wait (e : Chain) (Γ : Context k) (tag a) (u : Unique a) (fits : e.Fits) :
    e.compile Γ tag a ≠ .wait := by
  induction e generalizing Γ with
  | result p => exact p.no_wait Γ a tag u fits
  | bind x p b ih =>
    have uniq : Unique (a : Slots k (p.count + b.count)) := u
    obtain ⟨ul,ur⟩ := uniq.split
    rw [compile]
    cases h : p.compileAt Γ (first a) tag with
    | fail => exact fun e => by contradiction
    | wait => exact False.elim (p.no_wait _ _ _ ul fits.1 h)
    | ready l =>
      rw [Stage.bind]
      have ok := ih (put Γ x l.focus) _ ur fits.2
      cases h : b.compile (put Γ x l.focus) tag (last a) with
      | wait => exact False.elim (ok h)
      | _ => exact fun e => by contradiction

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain
