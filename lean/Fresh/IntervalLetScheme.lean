import Fresh.IntervalScope
import Fresh.IntervalLetTyping

/-!
A scheme is a formula with a distinguished result slot (outer 0).
All other outer slots refer to the environment. The same representation
serves imported signatures, lambda parameters and inferred let bindings.
-/
namespace Fresh.Interval.LetPoly
open Named (Value Term eval)
open Center (Declarations)

abbrev Bindings := List Formula

def Offers (p : Formula) (d : Declarations) (ρ : Named.Env) (t : Value) :=
  p.Sat d (push t ρ)

def interpret (d : Declarations) (Δ : Bindings) (ρ : Named.Env) : Context :=
  Δ.map fun p => Offers p d ρ

/-- Environment slot i becomes i+1 under a lambda or a monomorphic let.
    Slot zero in each scheme continues to name its own result. -/
def shift (p : Formula) := p.pull (push 0 (fun i => i+2))

def shared : Formula := .free [.same 0 1]

def enter (Δ : Bindings) : Bindings := shared :: Δ.map shift

theorem shift_exact (p d x ρ t) : Offers (shift p) d (push x ρ) t ↔ Offers p d ρ t := by
  unfold Offers shift
  rw [Formula.pull_exact]
  have eq : push t (push x ρ) ∘ push 0 (fun i => i+2) = push t ρ := by
    funext i; cases i <;> rfl
  rw [eq]

theorem enter_exact (d Δ x ρ) :
    interpret d (enter Δ) (push x ρ) = mono x :: interpret d Δ ρ := by
  simp only [interpret,enter,List.map_cons,List.map_map,List.cons.injEq]
  constructor
  · funext t
    apply propext
    simp [Offers,shared,Formula.free_exact,Center.Satisfies,Center.Meaning,mono,push]
  · apply List.map_congr_left
    intro p _
    funext t
    exact propext (shift_exact p d x ρ t)

/-- A monomorphic open term, including any centers nested in it. -/
def term (a : Term) : Formula :=
  let x := rename Nat.succ a
  .free [.within 0 [x] [x]]

theorem term_exact (d a ρ t) : Offers (term a) d ρ t ↔ t = eval ρ a := by
  simp only [Offers,term,Formula.free_exact,Center.Satisfies,List.forall_mem_singleton,
    Center.Meaning,Center.point,rename_exact]
  rfl

private def index (captured : List Nat) (i : Nat) :=
  if i ∈ captured then outer (i+1) else inner i

/-- A constrained signature at the interface to the surrounding program.
    The capture list is for imported signatures only. Local let bindings
    obtain their scopes directly from constraint generation. -/
def signature (captured : List Nat) (a : Term) (cs : Center.System) : Formula :=
  let f := index captured
  let x := rename f a
  ⟨.within (outer 0) [x] [x] :: cs.map (move f)⟩

theorem signature_exact (d captured a cs ρ t) :
    Offers (signature captured a cs) d ρ t ↔
      ∃ σ : Named.Env, (∀ i ∈ captured, σ i = ρ i) ∧ Center.Satisfies d cs σ ∧ t = eval σ a := by
  let read := fun τ : Named.Env => weave (push t ρ) τ ∘ index captured
  have cap (τ : Named.Env) (i) (m : i ∈ captured) : read τ i = ρ i := by
    simp [read,index,m,push]
  have law (τ : Named.Env) :
      Center.Satisfies d (signature captured a cs).clauses (weave (push t ρ) τ) ↔
        t = eval (read τ) a ∧ Center.Satisfies d cs (read τ) := by
    rw [← move_exact d (index captured) cs (weave (push t ρ) τ)]
    simp only [signature,Center.Satisfies,List.forall_mem_cons,Center.Meaning,
      Center.point,rename_exact,weave_outer,read]
    rfl
  simp only [Offers,Formula.Sat,law]
  constructor
  · rintro ⟨τ,h,s⟩
    exact ⟨read τ,cap τ,s,h⟩
  · rintro ⟨σ,h,s,eq⟩
    have same : read σ = σ := by
      funext i
      by_cases m : i ∈ captured
      · exact (cap σ i m).trans (h i m).symm
      · simp [read,index,m]
    exact ⟨σ,by rw [same]; exact ⟨eq,s⟩⟩

/-- Check a scheme at an open term. The leading new slot is equated
    with the term before it is hidden. -/
def atTerm (p : Formula) (a : Term) (f : Nat → Nat) : Formula :=
  let x := rename Nat.succ a
  ((p.pull (push 0 (Nat.succ ∘ f))).both (.free [.within 0 [x] [x]])).hide

theorem atTerm_exact (p a f d ρ) :
    (atTerm p a f).Sat d ρ ↔ Offers p d (ρ ∘ f) (eval ρ a) := by
  have read (u : Value) :
      push u ρ ∘ push 0 (Nat.succ ∘ f) = push u (ρ ∘ f) := by
    funext i; cases i <;> rfl
  simp only [atTerm,Formula.hide_exact,Formula.both_exact,Formula.pull_exact,read,
    Formula.free_exact,Center.Satisfies,List.forall_mem_singleton,Center.Meaning,
    Center.point,rename_exact]
  change (∃ u, Offers p d (ρ ∘ f) u ∧ u = eval ρ a) ↔ _
  simp

end Fresh.Interval.LetPoly
