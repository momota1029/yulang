import Fresh.EffectTwiceSource

/-! The elaborated response imposes exactly the callback contract.
    Iteration affects the execution, but cannot further constrain α. -/
namespace Fresh.Effect.Twice
open Interval Payload
open Named (Term)
variable {Γ : List Shape} {n : Nat}

def chainProgram : Nat → Program (.atom :: EndoShape :: Γ) .atom
  | 0 => .var .here
  | m+1 => .pipe (chainProgram m) (.var (.next .here))

def respond (f : Program Γ EndoShape) (t : Term) (m : Nat) : Program Γ EndoShape :=
  .endo t (.bind (.endo t f) (.fn (chainProgram m)))

theorem analyze_chain (m) :
    (chain (Γ := Γ) m).analyze = some (chainProgram m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chain,Source.analyze,ih,Source.analyze]; rfl

theorem analyze_response (f : Source Γ EndoShape) (t m) :
    (response f t m).analyze = f.analyze.map (fun p => respond p t m) := by
  simp only [response,Source.analyze,analyze_chain]
  cases f.analyze <;> rfl

private theorem ground_chain (m) (v ρ t) (w : World n)
    (s : Layout (chainProgram (Γ := Γ) m).core.sites n) (z)
    (δ : Context (ground v ρ) Γ) (f : Result (ground v ρ) EndoShape) :
    let fn := (restrict (ground v ρ) t f).2
    let arg := (ground v ρ).one t
    (chainProgram m).check (ground v ρ) w s z
      ((δ.put (a := EndoShape) (pureT fn)).put (a := .atom) (pureT arg)) =
        pureT (a := .atom) arg := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let fn := (restrict (ground v ρ) t f).2
    let arg := (ground v ρ).one t
    let γ := (δ.put (a := EndoShape) (pureT fn)).put (a := .atom) (pureT arg)
    change seqT (a := EndoShape) (b := .atom) (pureT fn)
      (fun g => seqT (a := .atom) (b := .atom)
        ((chainProgram m).check (ground v ρ) w (left s) z γ) g) = _
    erw [ih (left s)]
    apply Prod.ext
    · apply propext
      exact iff_of_true ⟨trivial,trivial,fun _ h => h⟩ trivial
    · rfl

theorem response_exact (f : Program Γ EndoShape) (m) (v ρ t) (w : World n)
    (s : Layout (respond f t m).core.sites n) (z) (δ : Context (ground v ρ) Γ) :
    (respond f t m).check (ground v ρ) w s z δ =
      restrict (ground v ρ) t (f.check (ground v ρ) w (left s) z δ) := by
  apply Prod.ext
  · apply propext
    let x := restrict (ground v ρ) t (f.check (ground v ρ) w (left s) z δ)
    let c := (chainProgram m).check (ground v ρ) w (right s) z
      ((δ.put (a := EndoShape) (pureT x.2)).put (a := .atom) (pureT ((ground v ρ).one t)))
    change ((x.1 ∧ True) ∧ c.1 ∧ (ground v ρ).require c.2 t) ↔ x.1
    have h : c = pureT (a := .atom) ((ground v ρ).one t) :=
      ground_chain m v ρ t w (right s) z δ _
    rw [h]
    exact ⟨fun p => p.1.1,fun p => ⟨⟨p,trivial⟩,trivial,fun _ l => l⟩⟩
  · rfl

/-- The rank-two type alone also admits identity and single application.
    Equality of all request traces characterizes the two-call arm. -/
theorem Events.twice_exact (target : Mark n) (m) :
    (∀ (f : Fn n) x, Events.handle target m (Events.send target (fun g => g x) (.ret f)) =
      Events.lift ((f x).bind f)) ↔ m = 2 := by
  constructor
  · intro all
    let f : Fn n := fun x => .ret (x+1)
    have count (k : Nat) : power f k 0 = .ret k := by
      induction k with
      | zero => rfl
      | succ k ih => change (power f k 0).bind f = _; rw [ih]; rfl
    have eq := all f 0
    rw [Events.handled,Trace.bind,count] at eq
    exact Events.ret.inj eq
  · rintro rfl
    exact Events.twice target

end Fresh.Effect.Twice
