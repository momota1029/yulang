import Fresh.EffectLinkSyntax

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Yulang Fresh.Interval

variable {k : Nat} {S : Type}

/-- Separate slots for each declaration. The empty bank still installs
    the integer and Boolean nodes required by scalar expressions. -/
def declare (Γ : Context k) : (fs : Functions) → Slots k (space fs) → Option (Problem 0 k)
  | [], _ => some (Poly.seed (fun _ => .var) int [])
  | f :: fs, a => do
    let q ← f.erase.declare Γ (first a)
    let r ← declare Γ fs (last a)
    pure (combine q r)

theorem declare_owned {Γ : Context k} {fs : Functions} {a q}
    (ok : declare Γ fs a = some q) : Owned a q.nodes := by
  induction fs generalizing q with
  | nil =>
    cases ok
    exact fun _ bad => False.elim (bad rfl)
  | cons f fs ih =>
    obtain ⟨l,h,r,t,rfl⟩ : ∃ l, f.erase.declare Γ (first a) = some l ∧
        ∃ r, declare Γ fs (last a) = some r ∧ combine l r = q := by
      simpa only [declare,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] using ok
    exact combine_owned (a := (a : Slots k (f.erase.count + space fs)))
      (f.erase.declare_owned _ _ h) (ih t)

theorem declare_exact (Γ : Context k) (fs : Functions) (a) (u : Unique a) (s)
    (m : Graph 0 S) (v) :
    (∃ q, declare Γ fs a = some q ∧ q.Models s m v) ↔ Declarations Γ m v fs a := by
  induction fs with
  | nil =>
    simp only [declare,Option.some.injEq,Declarations]
    constructor
    · rintro ⟨_,rfl,h⟩
      exact ((Poly.seed_exact ..).mp h).1
    · exact fun h => ⟨_,rfl,(Poly.seed_exact ..).mpr ⟨h,fun _ bad => by contradiction⟩⟩
  | cons f fs ih =>
    have uniq : Unique (a : Slots k (f.erase.count + space fs)) := u
    simp only [declare,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Declarations,Joint.declares_iff]
    rw [← f.erase.declare_exact Γ _ s,← ih _ uniq.split.2]
    constructor
    · rintro ⟨_,⟨l,h,r,t,rfl⟩,sat⟩
      have sep := apart uniq (f.erase.declare_owned _ _ h) (declare_owned t)
      obtain ⟨left,right⟩ := (combined sep ..).mp sat
      exact ⟨⟨l,h,left⟩,r,t,right⟩
    · rintro ⟨⟨l,h,left⟩,r,t,right⟩
      have sep := apart uniq (f.erase.declare_owned _ _ h) (declare_owned t)
      exact ⟨_,⟨l,h,r,t,rfl⟩,(combined sep ..).mpr ⟨left,right⟩⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
