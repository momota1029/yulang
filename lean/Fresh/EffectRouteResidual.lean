import Fresh.EffectRouteChecked

/-! An open diagram bounds the higher-order requests in the actual
    execution. External resumptions may supply arbitrary closures.
    Ordinary requests remain in the separate Trace layer. -/
namespace Fresh.Effect.Route
open Twice (Fn)
open Twice.Events (issue)
variable {h n : Nat} {α : Type}

def Covered (xs : List (Mark h)) : Event n h α → Prop
  | .ret _ => True
  | .ask _ _ k => ∀ i, Covered xs (k i)
  | .invoke o _ k => o ∈ xs ∧ ∀ f, Covered xs (k f)

theorem Covered.mono {xs ys : List (Mark h)} {x : Event n h α} (ok : Covered xs x)
    (incl : ∀ o ∈ xs, o ∈ ys) : Covered ys x := by
  induction x with
  | ret => trivial
  | ask _ _ _ ih => exact fun i => ih i (ok i)
  | invoke _ _ _ ih => exact ⟨incl _ ok.1,fun f => ih f (ok.2 f)⟩

theorem open_issue (s : Stack h Nat) (o : Mark h) (p : Trace n (Fn n))
    (k : Fn n → Event n h α) (d : Stack h Nat → Diagram h Nat)
    (next : ∀ t g, Covered (d t).residual (execute t (k g))) :
    let tree := match pick o s with
      | none => Diagram.openCall o (d s)
      | some (f,t) => Diagram.caught o f (d t)
    Covered tree.residual (execute s (issue o k p)) := by
  induction p with
  | ret x =>
    dsimp only
    cases eq : pick o s with
    | none =>
      rw [issue,execute,forward repeatAction eq]
      exact ⟨.head _,fun g => (next s g).mono (fun _ m => .tail o m)⟩
    | some pair =>
      obtain ⟨f,t⟩ := pair
      rw [issue,caught eq]
      exact next _ _
  | ask _ _ _ ih =>
    dsimp only
    rw [issue,execute,ask]
    exact ih

theorem open_choice (s : Stack h Nat) (p : Trace n Nat) (k : Nat → Event n h α)
    (xs) (next : ∀ i, Covered xs (execute s (k i))) :
    Covered xs (execute s (choose k p)) := by
  induction p with
  | ret => exact next _
  | ask _ _ _ ih =>
    rw [choose,execute,ask]
    exact ih

namespace Flow
variable {Γ : List Shape} {a : Shape}

theorem residual_bound (x : Code h Γ a) (s) (layout : Layout x.width n)
    (z) (σ : Env n Γ) :
    Covered (x.route s).residual (execute s (x.emit layout z σ)) := by
  induction x generalizing s with
  | done p =>
    change Covered [] (execute s (Twice.Events.lift (p.lower.compile layout z σ)))
    rw [pure]
    induction p.lower.compile layout z σ with
    | ret => trivial
    | ask _ _ _ ih => exact ih
  | install f _ ih => exact ih (f :: s) layout σ
  | invoke o p tail ih =>
    have bound := open_issue s o (p.lower.compile (left layout) z σ)
      (fun g => tail.emit (right layout) z (σ.put (a := EndoShape) (.ret g)))
      (fun t => tail.route t) (fun t _ => ih t _ _)
    rw [route]
    cases eq : pick o s <;> rw [eq] at bound <;> exact bound
  | branch test p l r ih jh =>
    apply open_choice
    intro i
    split
    · exact (ih s _ _).mono (fun _ m => List.mem_append_left _ m)
    · exact (jh s _ _).mono (fun _ m => List.mem_append_right _ m)

theorem build_route {x : Script h Γ a} {y} (ok : x.build = some y) (s) :
    x.route s = y.route s := by
  induction x generalizing s with
  | done =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rfl
  | install f _ ih =>
    obtain ⟨_,m,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ih m _
  | invoke o _ _ ih =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,m,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [route,ih m]
  | branch _ _ _ _ ih jh =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,l,sub⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,r,eq⟩ := Option.bind_eq_some_iff.mp sub
    cases eq
    simp only [route,ih l,jh r]

theorem pending_safe {x : Script h [] a} {s i o v d y}
    (wait : x.infer s i o v = .pending d) (built : x.build = some y) :
    Covered d.residual (execute s (y.emit id root Env.empty)) := by
  rw [((x.pending_exact ..).mp wait).1,build_route built]
  exact residual_bound ..

end Flow
end Fresh.Effect.Route
