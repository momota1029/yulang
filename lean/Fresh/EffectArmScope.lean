import Fresh.EffectTwiceSafety

/-! A solved interface may still refer to operation-local skolems.
    In a finite nominal type tree a name occurs exactly when changing
    that name alone can change the denoted type. -/
namespace Fresh.Effect.ArmScope
open Interval
open Named (Term Value eval)
open Universal (Agree names subst)

def closed (outer : List Nat) (t : Term) := (names t).all (fun x => decide (x ∈ outer))

def Stable (outer : List Nat) (t : Term) :=
  ∀ σ ρ, Agree outer σ ρ → eval σ t = eval ρ t

theorem depends_on {x : Nat} {t : Term} (mem : x ∈ names t) {σ ρ : Named.Env}
    (same : eval σ t = eval ρ t) : σ x = ρ x := by
  induction t with
  | var i => cases List.mem_singleton.mp mem; exact same
  | app k t ih => exact ih mem (Named.Tree.app.inj same).2
  | arr a b l r =>
    rcases List.mem_append.mp mem with m | m
    · exact l m (Named.Tree.arr.inj same).1
    · exact r m (Named.Tree.arr.inj same).2
  | atom | any => contradiction

theorem closed_exact (outer t) : closed outer t = true ↔ Stable outer t := by
  simp only [closed,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro ok σ ρ agree
    rw [← Universal.subst_eval,← Universal.subst_eval]
    exact Universal.depends _ fun i m => agree i (ok i m)
  · intro stable i mem
    by_cases m : i ∈ outer
    · exact m
    · let σ : Named.Env := fun j => if j = i then .atom .int else .atom .str
      let ρ : Named.Env := fun _ => .atom .str
      have eq := stable σ ρ (fun j h => ite_eq_right (fun e : j = i => m (e ▸ h)))
      have bad := depends_on mem eq
      simp [σ,ρ] at bad

/-- Check after a type substitution, including aliases under constructors
    and both sides of arrows. The substitution need only be defined on
    variables that actually occur. -/
theorem after_subst (outer : List Nat) (f : Nat → Term) (t : Term) :
    closed outer (subst f t) = true ↔ ∀ i ∈ names t, Stable outer (f i) := by
  induction t with
  | var i => simp [subst,names,closed_exact]
  | app k a ih => exact ih
  | arr a b l r =>
    rw [subst,show closed outer (.arr (subst f a) (subst f b)) =
        (closed outer (subst f a) && closed outer (subst f b)) by simp [closed,names],
      Bool.and_eq_true,l,r,names,List.forall_mem_append]
  | atom | any => simp [closed,subst,names]

structure Interface where
  result : Term
  captures : List Term
  resumed : Term
  residual : List Term := []

namespace Interface

def exports (s : Interface) := s.result :: s.resumed :: (s.captures ++ s.residual)

def check (s : Interface) (outer : List Nat) := s.exports.all (closed outer)

def Independent (s : Interface) (outer : List Nat) :=
  ∀ σ ρ, Agree outer σ ρ →
    eval σ s.result = eval ρ s.result ∧ eval σ s.resumed = eval ρ s.resumed ∧
    s.captures.map (eval σ) = s.captures.map (eval ρ) ∧
    s.residual.map (eval σ) = s.residual.map (eval ρ)

private theorem list_exact (ts : List Term) (outer) :
    (∀ t ∈ ts, Stable outer t) ↔
      ∀ σ ρ, Agree outer σ ρ → ts.map (eval σ) = ts.map (eval ρ) := by
  constructor
  · intro ok σ ρ h
    exact List.map_congr_left fun t m => ok t m _ _ h
  · intro ok t m σ ρ h
    exact (List.map_inj_left.mp (ok _ _ h)) _ m

theorem check_exact (s : Interface) (outer) :
    s.check outer = true ↔ s.Independent outer := by
  simp only [check,List.all_eq_true,closed_exact,exports,List.forall_mem_cons,
    List.forall_mem_append,list_exact]
  simp only [Independent,forall_and,Stable]

theorem reject (s : Interface) (outer) {t x} (slot : t ∈ s.exports)
    (appears : x ∈ names t) (localName : x ∉ outer) : s.check outer = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact localName (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok _ slot) _ appears))

end Interface
end Fresh.Effect.ArmScope
