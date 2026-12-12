import Fresh.EffectPolyLower

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
open Yulang
variable {k : Nat} {S : Type} {le : Order k}


theorem Lambda.settled (f : Lambda) (Γ caller : Context k) (a : Slots k f.count)
    (u : Unique a) (tag args) (fits : args.arity ≤ f.positional.length) :
    f.compile Γ caller a tag args ≠ .wait := by
  rw [compile]
  cases eq : f.generate Γ caller a tag args with
  | none => exact fun bad => by contradiction
  | some pair =>
    obtain ⟨⟨sig,act⟩,cs⟩ := pair
    obtain ⟨df,actual⟩ := (f.generate_exact Γ caller a tag args (fun _ _ => True) sig act).mp
      ⟨cs,eq,fun _ _ => trivial⟩
    obtain ⟨_,_,shape⟩ := df.spine_ok u
    let q := seed sig.fn.nodes sig.fn.root cs
    change (prepare sig.params act.view act.call).bind (checkInput q sig.params) ≠ .wait
    rcases Arguments.ready actual sig.params with bad|⟨i,b,len⟩
    · rw [bad]; exact fun h => by contradiction
    have walkable : ∃ r, walk q.nodes q.focus i.rest = .ready r :=
      shape.walkable (len ▸ fits)
    obtain ⟨r,w⟩ := walkable
    rw [b,Stage.bind,checkInput]
    cases translate (Pattern.generate sig.params i.src) <;> simp [w,Stage.bind]

theorem before_settled {A : Type} (x : Build k A) (cont : A → Code k)
    (done : ∀ y, cont y ≠ .wait) : before x cont ≠ .wait := by
  cases x with
  | none => exact fun bad => by contradiction
  | some pair =>
    obtain ⟨y,cs⟩ := pair
    rw [before]
    cases h : cont y with
    | wait => exact False.elim (done _ h)
    | fail => exact fun bad => by contradiction
    | ready p => cases p; exact fun bad => by contradiction

theorem join_settled (l : Stage (Problem 0 k)) (r : Problem 0 k → Code k)
    (h : l ≠ .wait) (done : ∀ q, r q ≠ .wait) : join l r ≠ .wait := by
  cases l with
  | wait => exact False.elim (h rfl)
  | fail => exact fun bad => by contradiction
  | ready q =>
    rw [join,Stage.bind]
    cases eq : r q with
    | wait => exact False.elim (done _ eq)
    | fail => exact fun bad => by contradiction
    | ready p => cases p; exact fun bad => by contradiction

def Uses.Fits (f : Lambda) : Uses → Prop
  | .result _ => True
  | .letVal _ _ b | .apply _ _ _ b => b.Fits f
  | .call _ args b => args.arity ≤ f.positional.length ∧ b.Fits f

theorem Uses.settled {f : Lambda} (Γ : Context k) (tag) (s : Locals k)
    (b : Uses) (a : Slots k (b.count f)) (u : Unique a) (fits : b.Fits f) :
    b.compile f Γ tag s a ≠ .wait := by
  induction b generalizing s with
  | result i => rw [compile]; split <;> exact fun bad => by contradiction
  | letVal _ _ _ ih | apply _ _ _ _ ih =>
    rw [compile]
    exact before_settled _ _ (fun _ => ih _ _ u fits)
  | call x args b ih =>
    rw [compile]
    exact join_settled _ _ (f.settled _ _ _ u.split.1 _ _ fits.1)
      (fun _ => ih _ _ u.split.2 fits.2)

theorem Block.no_wait (e : Block) (fits : e.body.Fits e.fn) : e.lower ≠ .wait := by
  have u : Unique (last (m := e.fn.count) (l := e.body.count e.fn) (fresh e.count)) :=
    (unique _).split.2
  rw [lower]
  apply join_settled
  · unfold stage; split <;> exact fun bad => by contradiction
  · exact fun _ => e.body.settled _ _ _ _ u fits

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
