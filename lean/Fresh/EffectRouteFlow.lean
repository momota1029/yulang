import Fresh.EffectRouteRun

/-! Infer a tree of capture sites. Both alternatives use the stack
    present before the branch. A miss remains an open operation and
    does not consume any frame. -/
namespace Fresh.Effect.Route

abbrev Language := List Shape → Shape → Type

inductive Flow (h : Nat) (β : Type) (E : Language) : List Shape → Shape → Type where
  | done (e : E Γ a) : Flow h β E Γ a
  | invoke (o : Mark h) (arg : E Γ EndoShape)
      (tail : Flow h β E (EndoShape :: Γ) a) : Flow h β E Γ a
  | branch (test : Nat → Bool) (x : E Γ .atom) (yes no : Flow h β E Γ a) : Flow h β E Γ a
  | install (f : Frame h β) (x : Flow h β E Γ a) : Flow h β E Γ a

inductive Diagram (h : Nat) (β : Type) where
  | stop
  | openCall (o : Mark h) (next : Diagram h β)
  | caught (o : Mark h) (f : Frame h β) (next : Diagram h β)
  | fork (yes no : Diagram h β)

variable {h : Nat} {β : Type} {Γ : List Shape} {a : Shape} {E : Language}

namespace Diagram

def fill (s : Stack h β) : Diagram h β → Diagram h β
  | .stop => .stop
  | .openCall o x =>
    match pick o s with
    | none => .openCall o (fill s x)
    | some (f,t) => .caught o f (fill t x)
  | .caught o f x => .caught o f (fill s x)
  | .fork l r => .fork (fill s l) (fill s r)

def residual : Diagram h β → List (Mark h)
  | .stop => []
  | .openCall o x => o :: x.residual
  | .caught _ _ x => x.residual
  | .fork l r => l.residual ++ r.residual

theorem stable (d : Diagram h β) (ok : d.residual = []) (s) : d.fill s = d := by
  induction d with
  | stop => rfl
  | openCall => contradiction
  | caught _ _ _ ih => rw [fill,ih ok]
  | fork _ _ l r =>
    obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp ok
    rw [fill,l a,r b]

def assigned : Diagram h β → List (Mark h × Frame h β)
  | .stop => []
  | .openCall _ x => x.assigned
  | .caught o f x => (o,f) :: x.assigned
  | .fork l r => l.assigned ++ r.assigned

theorem retained (d : Diagram h β) (s) : d.assigned.Sublist (d.fill s).assigned := by
  induction d generalizing s with
  | stop => exact .slnil
  | caught _ _ _ ih => exact (ih _).cons_cons _
  | fork _ _ l r => exact (l _).append (r _)
  | openCall o _ ih =>
    rw [fill]
    cases pick o s with
    | none => exact ih _
    | some p => exact (ih p.2).cons _

end Diagram

namespace Flow

def route {Γ a} : Flow h β E Γ a → Stack h β → Diagram h β
  | .done _, _ => .stop
  | .invoke o _ x, s =>
    match pick o s with
    | none => .openCall o (x.route s)
    | some (f,t) => .caught o f (x.route t)
  | .branch _ _ l r, s => .fork (l.route s) (r.route s)
  | .install f x, s => x.route (f :: s)

theorem incremental (x : Flow h β E Γ a) (s t) :
    x.route (s ++ t) = (x.route s).fill t := by
  induction x generalizing s t with
  | done => rfl
  | install f _ ih => exact ih (f :: s) t
  | branch _ _ _ _ l r => rw [route,route,Diagram.fill,l,r]
  | invoke o _ x ih =>
    cases eq : pick o s with
    | none =>
      simp only [route,eq,later eq,Diagram.fill]
      cases pick o t with
      | none => exact congrArg (Diagram.openCall _) (ih s t)
      | some p => exact congrArg (Diagram.caught _ p.1) (ih s p.2)
    | some p =>
      obtain ⟨f,u⟩ := p
      simp only [route,eq,before eq,Diagram.fill,ih]

def arms {Γ a} : Flow h β E Γ a → Stack h β
  | .done _ => []
  | .invoke _ _ x => x.arms
  | .branch _ _ x y => x.arms ++ y.arms
  | .install f x => f :: x.arms

theorem origin_of {o f} (x : Flow h β E Γ a) (s)
    (occurs : (o,f) ∈ (x.route s).assigned) :
    o = f.target ∧ (f ∈ s ∨ f ∈ x.arms) := by
  induction x generalizing s with
  | done => contradiction
  | install g x ih =>
    have orig := ih (g :: s) occurs
    simp only [arms,List.mem_cons] at *
    exact ⟨orig.1,by rcases orig.2 with (m|m)|m <;> simp [m]⟩
  | branch _ _ x y l r =>
    rcases List.mem_append.mp occurs with m | m
    · exact (l s m).imp_right (Or.imp_right (List.mem_append_left _))
    · exact (r s m).imp_right (Or.imp_right (List.mem_append_right _))
  | invoke p _ x ih =>
    rw [route] at occurs
    cases eq : pick p s with
    | none => rw [eq] at occurs; exact ih s occurs
    | some pair =>
      obtain ⟨g,t⟩ := pair
      rw [eq] at occurs
      obtain ⟨mem,same,sub⟩ := ((pick_exact ..).mp eq).member
      rcases List.mem_cons.mp occurs with m | m
      · cases m; exact ⟨same,.inl mem⟩
      · exact (ih t m).imp_right (Or.imp_left (sub f))

def inspect (x : Flow h ArmScope.Arm E Γ a) (s v) :=
  if check (s ++ x.arms) v then some (x.route s) else none

theorem inspect_exact (x : Flow h ArmScope.Arm E Γ a) (s v d) :
    x.inspect s v = some d ↔
      (∀ f ∈ s ++ x.arms, f.arm.Valid v) ∧ d = x.route s := by
  rw [inspect,← check_exact]
  cases check (s ++ x.arms) v <;> simp [eq_comm]

theorem safe_arms (x : Flow h ArmScope.Arm E Γ a) (s v)
    (checked : check (s ++ x.arms) v = true) {o f}
    (hit : (o,f) ∈ (x.route s).assigned) :
    o = f.target ∧ f.arm.types.Independent f.arm.outer ∧ ∀ ρ, f.arm.At v ρ := by
  obtain ⟨eq,mem⟩ := x.origin_of s hit
  exact ⟨eq,(check_exact ..).mp checked f (List.mem_append.mpr mem)⟩

end Flow
end Fresh.Effect.Route
