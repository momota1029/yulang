import Fresh.IntervalReport

/-!
A finite system with two sorts of names. Even numbers refer to the
ambient assignment, odd numbers to existential centers. Reindex the
whole clause, including centers that occur only in interval endpoints.
-/
namespace Fresh.Interval.LetPoly
open Named (Term eval)
open Center (Declarations Clause)

def rename (f : Nat → Nat) : Term → Term
  | .var i => .var (f i)
  | .any => .any
  | .atom a => .atom a
  | .app k x => .app k (rename f x)
  | .arr x y => .arr (rename f x) (rename f y)

def move (f : Nat → Nat) : Clause → Clause
  | .le a b => .le (rename f a) (rename f b)
  | .same i j => .same (f i) (f j)
  | .within i lo hi => .within (f i) (lo.map (rename f)) (hi.map (rename f))

theorem rename_exact (f t ρ) : eval ρ (rename f t) = eval (ρ ∘ f) t := by
  induction t <;> simp_all [eval,rename]

theorem move_exact (d f) (cs : Center.System) (ρ) :
    Center.Satisfies d (cs.map (move f)) ρ ↔ Center.Satisfies d cs (ρ ∘ f) := by
  simp only [Center.Satisfies,List.forall_mem_map]
  apply forall_congr'
  intro c
  cases c <;> simp only [move,Center.Meaning,Center.Holds,List.forall_mem_map,
    rename_exact,Function.comp_apply]

def push {α : Type} (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | i+1 => xs i

def outer (i : Nat) := 2*i
def inner (i : Nat) := 2*i+1

def weave {α : Type} (l r : Nat → α) (i : Nat) :=
  if i % 2 = 0 then l (i / 2) else r (i / 2)

variable {α : Type}

@[simp] theorem weave_outer (l r : Nat → α) (i) : weave l r (outer i) = l i := by
  simp [weave,outer]

@[simp] theorem weave_inner (l r : Nat → α) (i) : weave l r (inner i) = r i := by
  unfold weave inner
  rw [ite_eq_right (by omega), show (2*i+1)/2 = i by omega]

theorem slots {l r : Nat → α} (h : ∀ i, l (outer i) = r (outer i))
    (k : ∀ i, l (inner i) = r (inner i)) : l = r := by
  funext i
  by_cases e : i % 2 = 0
  · have eq : i = outer (i/2) := by unfold outer; omega
    exact eq.symm ▸ h (i/2)
  · have eq : i = inner (i/2) := by unfold inner; omega
    exact eq.symm ▸ k (i/2)

theorem unpack (ρ : Nat → α) : weave (ρ ∘ outer) (ρ ∘ inner) = ρ := by
  apply slots <;> simp

/-- A formula denotes a predicate on the outer centers. Its witnesses
    are private to each occurrence, even for two copies of one formula. -/
structure Formula where
  clauses : Center.System
  deriving Repr

namespace Formula

def Sat (p : Formula) (d : Declarations) (ρ : Named.Env) :=
  ∃ τ : Named.Env, Center.Satisfies d p.clauses (weave ρ τ)

def free (cs : Center.System) : Formula := ⟨cs.map (move outer)⟩

def pull (p : Formula) (f : Nat → Nat) : Formula :=
  ⟨p.clauses.map (move (weave (outer ∘ f) inner))⟩

def both (p q : Formula) : Formula :=
  ⟨p.clauses.map (move (weave outer (inner ∘ outer))) ++
   q.clauses.map (move (weave outer (inner ∘ inner)))⟩

/-- Bind the leading external slot, preserving all previous locals. -/
def hide (p : Formula) : Formula :=
  ⟨p.clauses.map (move (weave (push (inner 0) outer) (inner ∘ Nat.succ)))⟩

theorem free_exact (cs d ρ) : (free cs).Sat d ρ ↔ Center.Satisfies d cs ρ := by
  have read (τ : Named.Env) : weave ρ τ ∘ outer = ρ := by funext i; simp
  simp only [Sat,free,move_exact,read]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨ρ,h⟩⟩

theorem pull_exact (p f d ρ) : (pull p f).Sat d ρ ↔ Sat p d (ρ ∘ f) := by
  unfold Sat pull
  apply exists_congr
  intro τ
  have eq : weave ρ τ ∘ weave (outer ∘ f) inner = weave (ρ ∘ f) τ := by
    apply slots <;> simp
  rw [move_exact,eq]

theorem both_exact (p q d ρ) : (both p q).Sat d ρ ↔ Sat p d ρ ∧ Sat q d ρ := by
  have read (τ : Named.Env) (f : Nat → Nat) :
      weave ρ τ ∘ weave outer (inner ∘ f) = weave ρ (τ ∘ f) := by
    apply slots <;> simp
  have append (a b σ) : Center.Satisfies d (a ++ b) σ ↔ Center.Satisfies d a σ ∧ Center.Satisfies d b σ := by
    simp only [Center.Satisfies,List.forall_mem_append]
  simp only [Sat,both,append,move_exact,read]
  constructor
  · rintro ⟨τ,a,b⟩; exact ⟨⟨_,a⟩,_,b⟩
  · rintro ⟨⟨τ,a⟩,σ,b⟩
    refine ⟨weave τ σ,?_⟩
    rw [show weave τ σ ∘ outer = τ by funext i; simp,
        show weave τ σ ∘ inner = σ by funext i; simp]
    exact ⟨a,b⟩

theorem hide_exact (p d ρ) : (hide p).Sat d ρ ↔ ∃ x, Sat p d (push x ρ) := by
  have read (τ : Named.Env) :
      weave ρ τ ∘ weave (push (inner 0) outer) (inner ∘ Nat.succ) =
        weave (push (τ 0) ρ) (τ ∘ Nat.succ) := by
    apply slots
    · intro i; cases i <;> simp [push]
    · simp
  simp only [Sat,hide,move_exact,read]
  exact ⟨fun ⟨τ,h⟩ => ⟨_,_,h⟩,fun ⟨x,τ,h⟩ => ⟨push x τ,h⟩⟩

end Formula
end Fresh.Interval.LetPoly
