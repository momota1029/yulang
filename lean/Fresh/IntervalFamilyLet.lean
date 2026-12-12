import Fresh.IntervalQualifiedSolver

/-!
Lift the existing let calculus to finite alternatives. A value binding
exports all alternatives. Checking its RHS must not commit the body to
the branch used for that check. A computed binding shares one type.
-/
namespace Fresh.Interval.Scc.Constrained.Family
open LetPoly (Formula Offers push)
open Center (Declarations)

abbrev Bindings := List Family

def interpret (v : Declarations) (Δ : Bindings) (ρ : Named.Env) : LetPoly.Context :=
  Δ.map fun xs => Gives xs v ρ

def enter (Δ : Bindings) : Bindings :=
  [LetPoly.shared] :: Δ.map (List.map LetPoly.shift)

def pair (f : Formula → Formula → Formula) (xs ys : Family) : Family :=
  xs.flatMap fun p => ys.map (f p)

def generate (v : Declarations) (Δ : Bindings) : LetPoly.Expr → Family
  | .var i => (Δ[i]?.getD []).map LetPoly.use
  | .lit b => [LetPoly.generate v [] (.lit b)]
  | .lam b => (generate v (enter Δ) b).map LetPoly.lambda
  | .app f x => pair LetPoly.applyFn (generate v Δ f) (generate v Δ x)
  | .bind e b =>
    let raw := generate v Δ e
    if e.isValue then
      let rhs := raw.map (LetPoly.save v)
      pair LetPoly.valueLet rhs (generate v (rhs :: Δ) b)
    else pair LetPoly.monoLet raw (generate v (enter Δ) b)

private theorem mapped (f : Formula → Formula) (xs : Family) (v ρ t) :
    Gives (xs.map f) v ρ t ↔ ∃ p ∈ xs, Offers (f p) v ρ t := by
  constructor
  · rintro ⟨_,mem,o⟩
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp mem
    exact ⟨p,m,o⟩
  · rintro ⟨p,m,o⟩; exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,o⟩

private theorem paired (f xs ys v ρ t) :
    Gives (pair f xs ys) v ρ t ↔ ∃ p ∈ xs, ∃ q ∈ ys, Offers (f p q) v ρ t := by
  constructor
  · rintro ⟨_,mem,o⟩
    obtain ⟨p,mp,e⟩ := List.mem_flatMap.mp mem
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp e
    exact ⟨_,mp,_,mq,o⟩
  · rintro ⟨p,mp,q,mq,o⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨_,mp,List.mem_map.mpr ⟨_,mq,rfl⟩⟩,o⟩

theorem enter_exact (v Δ a ρ) :
    interpret v (enter Δ) (push a ρ) = LetPoly.mono a :: interpret v Δ ρ := by
  simp only [interpret,enter,List.map_cons,List.map_map,List.cons.injEq]
  constructor
  · funext t
    apply propext
    simp [Gives,Offers,LetPoly.shared,Formula.free_exact,Center.Satisfies,Center.Meaning,
      LetPoly.mono,push]
  · apply List.map_congr_left
    intro xs _
    funext t
    apply propext
    simp only [Function.comp_apply,mapped,LetPoly.shift_exact]
    rfl

theorem var_exact (v Δ i ρ t) :
    Gives (generate v Δ (.var i)) v ρ t ↔ LetPoly.Typing v (interpret v Δ ρ) (.var i) t := by
  rw [generate,mapped,LetPoly.Typing,interpret,List.getElem?_map]
  cases h : Δ[i]? with
  | none =>
    letI : Nonempty (Named.Value → Prop) := ⟨fun _ => False⟩
    simp
  | some xs =>
    simp only [Option.map_some,Option.getD_some,Option.some.injEq,LetPoly.use_exact]
    constructor
    · rintro ⟨p,m,u,o,le⟩; exact ⟨_,u,rfl,⟨p,m,o⟩,le⟩
    · rintro ⟨_,u,rfl,⟨p,m,o⟩,le⟩; exact ⟨p,m,u,o,le⟩

private theorem lam (xs : Family) (v ρ t) :
    Gives (xs.map LetPoly.lambda) v ρ t ↔
      ∃ a r, Gives xs v (push a ρ) r ∧ Center.Le v (.arr a r) t := by
  simp only [mapped,LetPoly.lambda_exact]
  constructor
  · rintro ⟨p,m,a,r,o,le⟩; exact ⟨a,r,⟨p,m,o⟩,le⟩
  · rintro ⟨a,r,⟨p,m,o⟩,le⟩; exact ⟨p,m,a,r,o,le⟩

private theorem app (xs ys v ρ t) :
    Gives (pair LetPoly.applyFn xs ys) v ρ t ↔
      ∃ a r, Gives xs v ρ (.arr a r) ∧ Gives ys v ρ a ∧ Center.Le v r t := by
  simp only [paired,LetPoly.applyFn_exact]
  constructor
  · rintro ⟨p,mp,q,mq,a,r,f,x,le⟩; exact ⟨a,r,⟨p,mp,f⟩,⟨q,mq,x⟩,le⟩
  · rintro ⟨a,r,⟨p,mp,f⟩,⟨q,mq,x⟩,le⟩; exact ⟨p,mp,q,mq,a,r,f,x,le⟩

private theorem value (xs ys v ρ t) :
    Gives (pair LetPoly.valueLet xs ys) v ρ t ↔
      (∃ a, Gives xs v ρ a) ∧ Gives ys v ρ t := by
  simp only [paired,LetPoly.valueLet_exact]
  constructor
  · rintro ⟨p,mp,q,mq,⟨a,x⟩,y⟩; exact ⟨⟨a,p,mp,x⟩,q,mq,y⟩
  · rintro ⟨⟨a,p,mp,x⟩,q,mq,y⟩; exact ⟨p,mp,q,mq,⟨a,x⟩,y⟩

private theorem computed (xs ys v ρ t) :
    Gives (pair LetPoly.monoLet xs ys) v ρ t ↔
      ∃ a, Gives xs v ρ a ∧ Gives ys v (push a ρ) t := by
  simp only [paired,LetPoly.monoLet_exact]
  constructor
  · rintro ⟨p,mp,q,mq,a,x,y⟩; exact ⟨a,⟨p,mp,x⟩,q,mq,y⟩
  · rintro ⟨a,⟨p,mp,x⟩,q,mq,y⟩; exact ⟨p,mp,q,mq,a,x,y⟩

theorem generate_exact (v Δ e ρ t) :
    Gives (generate v Δ e) v ρ t ↔ LetPoly.Typing v (interpret v Δ ρ) e t := by
  induction e generalizing Δ ρ t with
  | var => exact var_exact _ _ _ _ _
  | lit => simp [generate,Gives,LetPoly.generate_exact,LetPoly.Typing]
  | lam b ih => simp only [generate,lam,LetPoly.Typing,ih,enter_exact]
  | app f x hf hx => simp only [generate,app,LetPoly.Typing,hf,hx]
  | bind e b he hb =>
    rw [generate]
    cases h : e.isValue with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,computed,he,hb,enter_exact,LetPoly.computed_let h]
    | true =>
      have rhs (a) : Gives ((generate v Δ e).map (LetPoly.save v)) v ρ a ↔
          LetPoly.Typing v (interpret v Δ ρ) e a := by
        rw [mapped,← he]
        simp only [Gives,Offers,LetPoly.save_exact]
      have eq : interpret v (((generate v Δ e).map (LetPoly.save v)) :: Δ) ρ =
          LetPoly.Typing v (interpret v Δ ρ) e :: interpret v Δ ρ := by
        simp only [interpret,List.map_cons,List.cons.injEq,and_true]
        funext a; exact propext (rhs a)
      simp only [↓reduceIte,value,rhs,hb,eq,LetPoly.value_let h]

end Fresh.Interval.Scc.Constrained.Family
