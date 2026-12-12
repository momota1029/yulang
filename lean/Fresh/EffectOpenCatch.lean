import Fresh.EffectOpenArms

/-! A shallow resumption gets the entire input, including both holes.
    Only the incoming row is subject to subtraction. -/
namespace Fresh.Effect.Branch.Open
variable {n : Nat}

def Table.returns {as : Cases n} (v : Table as) (Γ : Frame n) (d : Ty) :=
  match as with
  | [] => Plan.pure d
  | _ :: _ => v.build Γ (.start d)

theorem Table.returned {as : Cases n} (v : Table as) (Γ d a z m ops) :
    (v.returns Γ d).close a =
    Returns.infer (Γ.read a) (d.read a.vals) (handler z m ops as).values := by
  cases as with
  | nil => rfl
  | cons => exact v.correct Γ (.start d) a

structure Handling (h : Handler n) where
  build : Frame n → Result n → Plan n
  correct : ∀ Γ s a, (build Γ s).close a = h.infer (Γ.read a) (s.read a)

def combine (z : Zone n) (ops : Ops n) (s v b : Result n) : Result n :=
  ⟨.plus v.vals b.vals,.plus (Eff.rest z ops s.row) (.plus v.row b.row)⟩

theorem combine_read (h : Handler n) (s v b a) :
    (combine h.zone h.ops s v b).read a = h.result (s.read a) (v.read a) (b.read a) := by
  simp [Result.read,combine,Handler.result,Ty.read,Eff.erase_plus,Eff.erase_rest]

def handling (z : Zone n) (m : Permission) {ops as} (o : Operations ops) (v : Table as) :
    Handling (handler z m ops as) where
  build Γ s := (v.returns Γ s.vals).pair (o.build (Γ.push s) m) (combine z ops s)
  correct Γ s a := by
    rw [Plan.close_pair _ _ _ (combine z ops s) _ (combine_read (handler z m ops as) s _ _ a),
      v.returned _ _ _ z m ops,o.correct]
    rfl

def Builder.catchWith {x : Code n} {h} (b : Builder x) (c : Handling h) :
    Builder (x.catchWith h) where
  build Γ :=
    let p := b.build Γ
    p.pair (c.build Γ p.out) fun _ t => t
  correct Γ a := by
    simp only [Code.catchWith,← b.correct Γ a]
    rw [Plan.close_pair _ _ _ _ (fun _ t => t) rfl,c.correct]
    cases eq : (b.build Γ).close a with
    | none => rfl
    | some s =>
      rw [Plan.value eq,Option.bind_some,Option.bind_some]
      cases h.infer (Γ.read a) s <;> rfl

end Fresh.Effect.Branch.Open
