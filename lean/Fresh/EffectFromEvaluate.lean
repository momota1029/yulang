import Fresh.EffectFromValue

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
variable {k : Nat} {le : Order k}

namespace Term

def run (env : Store) : Term → Option Value
  | .num i => some (.num i)
  | .bit b => some (.bit b)
  | .var x => env x
  | .add a b => do
    let .num x ← a.run env | none
    let .num y ← b.run env | none
    return .num (x + y)
  | .zero a => do
    let .num x ← a.run env | none
    return .bit (decide (x = 0))
  | .bind x l r => do
    let v ← l.run env
    r.run (set env x v)

theorem safe (ok : Proper le) (e : Term) {Γ env t}
    (ctx : Valid le Γ env) (h : e.Types le Γ t) :
    ∃ v, e.run env = some v ∧ Holds le t v := by
  induction e generalizing Γ env t with
  | num i => cases h; exact ⟨_,rfl,ok.refl _⟩
  | bit b => cases h; exact ⟨_,rfl,ok.refl _⟩
  | var => exact ctx _ _ h
  | add _ _ il ir =>
    obtain ⟨_,a,_,b,x,y,rfl⟩ := h
    obtain ⟨_,l,u⟩ := il ctx a
    obtain ⟨_,r,w⟩ := ir ctx b
    obtain ⟨i,rfl⟩ := ok.num x u
    obtain ⟨j,rfl⟩ := ok.num y w
    exact ⟨.num (i+j),by simp [run,l,r],ok.refl _⟩
  | zero _ ih =>
    obtain ⟨_,a,x,rfl⟩ := h
    obtain ⟨_,l,u⟩ := ih ctx a
    obtain ⟨i,rfl⟩ := ok.num x u
    exact ⟨.bit (decide (i = 0)),by simp [run,l],ok.refl _⟩
  | bind _ _ _ il ir =>
    obtain ⟨_,a,b⟩ := h
    obtain ⟨v,e,u⟩ := il ctx a
    simp only [run,e]
    exact ir (extend ctx u) b

end Term

def Related (le : Order k) (d : Shape (Ref k)) (r : Store) := Eval.Represents (Holds le) d r

theorem overlay_rel {a b : Context k} {v w : Store}
    (l : ∀ i, Option.Rel (Holds le) (a i) (v i))
    (r : ∀ i, Option.Rel (Holds le) (b i) (w i)) (i) :
    Option.Rel (Holds le) (overlay a b i) (overlay v w i) := by
  unfold overlay
  have h := l i
  generalize a i = ai at h ⊢
  generalize v i = vi at h ⊢
  cases h with
  | none => exact r i
  | some h => exact .some h

theorem fixed_rel {a : Context k} {v : Store} (h : ∀ i, Option.Rel (Holds le) (a i) (v i)) :
    Related le (.fixed a) v :=
  ⟨a,(Shape.fixed_exact ..).mpr rfl,h⟩

theorem single_rel {x : Nat} {a v} (h : Holds le a v) (i) :
    Option.Rel (Holds le) (single x a i) (single x v i) := by
  by_cases e : x = i
  · simp only [single,e,↓reduceIte]; exact .some h
  · simp only [single,e,↓reduceIte]; exact .none

end Fresh.Effect.Branch.Regular.Nested.Args.Source
