import Fresh.IntervalUniversalNames

/-! Find one forced binding or a constructor clash in a list of
    equations. The two sides of an arrow are compared for equality. -/
namespace Fresh.Interval.Unify
open Named (Tree Value)
open Universal (subst names)

abbrev Equations (α : Type) := List (Tree α × Tree α)

variable {α : Type}

def Solution (es : Equations α) (σ : α → Value) :=
  ∀ e ∈ es, subst σ e.1 = subst σ e.2

def Covered (xs : List α) (t : Tree α) := ∀ i ∈ names t, i ∈ xs

def Scoped (xs : List α) (es : Equations α) :=
  ∀ e ∈ es, Covered xs e.1 ∧ Covered xs e.2

inductive Step (α : Type) where
  | done
  | clash
  | bind (i : α) (t : Tree α)

def Step.next (a b : Step α) := match a with
  | .done => b
  | _ => a

def Explains (xs : List α) (P : (α → Value) → Prop) : Step α → Prop
  | .done => ∀ σ, P σ
  | .clash => ∀ σ, ¬ P σ
  | .bind i t => i ∈ xs ∧ Covered xs t ∧ t ≠ .var i ∧ ∀ σ, P σ → σ i = subst σ t

variable {xs : List α} {P Q : (α → Value) → Prop} {a b : Step α}

theorem Explains.and (l : Explains xs P a) (r : Explains xs Q b) :
    Explains xs (fun σ => P σ ∧ Q σ) (a.next b) := by
  cases a with
  | done =>
    cases b with
    | done => exact fun σ => ⟨l σ,r σ⟩
    | clash => exact fun σ h => r σ h.2
    | bind => exact ⟨r.1,r.2.1,r.2.2.1,fun σ h => r.2.2.2 σ h.2⟩
  | clash => exact fun σ h => l σ h.1
  | bind => exact ⟨l.1,l.2.1,l.2.2.1,fun σ h => l.2.2.2 σ h.1⟩

variable [DecidableEq α]

def variableStep (i : α) (t : Tree α) : Step α :=
  if t = .var i then .done else .bind i t

def compareTrees : Tree α → Tree α → Step α
  | .var i, t => variableStep i t
  | t, .var i => variableStep i t
  | .any, .any => .done
  | .atom a, .atom b => if a = b then .done else .clash
  | .app f a, .app g b => if f = g then compareTrees a b else .clash
  | .arr a b, .arr x y => (compareTrees a x).next (compareTrees b y)
  | _, _ => .clash

theorem variable_exact {i : α} {t} (m : Covered xs (.var i)) (h : Covered xs t) :
    Explains xs (fun σ => σ i = subst σ t) (variableStep i t) := by
  unfold variableStep
  split
  · subst t; exact fun _ => rfl
  · rename_i ne
    exact ⟨m _ List.mem_cons_self,h,ne,fun _ e => e⟩

private theorem symmetric {i : α} {t} (m : Covered xs (.var i)) (h : Covered xs t) :
    Explains xs (fun σ => subst σ t = σ i) (variableStep i t) := by
  have eq : (fun σ : α → Value => subst σ t = σ i) = (fun σ => σ i = subst σ t) :=
    funext fun _ => propext eq_comm
  rw [eq]
  exact variable_exact m h

theorem compare_exact {t u : Tree α} (l : Covered xs t) (r : Covered xs u) :
    Explains xs (fun σ => subst σ t = subst σ u) (compareTrees t u) := by
  induction t generalizing u with
  | var i => exact variable_exact l r
  | app f t ih =>
    cases u with
    | var j =>
      exact symmetric r l
    | app g u =>
      rw [compareTrees]
      split
      · subst g; simp only [subst,Tree.app.injEq,true_and]; exact ih l r
      · rename_i ne
        exact fun _ eq => ne (Tree.app.inj eq).1
    | _ => exact fun _ eq => by contradiction
  | arr a b ha hb =>
    cases u with
    | var j =>
      exact symmetric r l
    | arr x y =>
      rw [Covered,names,List.forall_mem_append] at l r
      simp only [compareTrees,subst,Tree.arr.injEq]
      exact (ha l.1 r.1).and (hb l.2 r.2)
    | _ => exact fun _ eq => by contradiction
  | atom c =>
    cases u with
    | var j =>
      exact symmetric r l
    | atom d =>
      rw [compareTrees]
      split
      · subst d; exact fun _ => rfl
      · rename_i ne
        exact fun _ eq => ne (Tree.atom.inj eq)
    | _ => exact fun _ eq => by contradiction
  | any =>
    cases u with
    | var j =>
      exact symmetric r l
    | any => exact fun _ => rfl
    | _ => exact fun _ eq => by contradiction

def scan : Equations α → Step α
  | [] => .done
  | (a,b) :: es => (compareTrees a b).next (scan es)

theorem scan_exact {es : Equations α} (h : Scoped xs es) :
    Explains xs (Solution es) (scan es) := by
  induction es with
  | nil => exact fun _ => by simp [Solution]
  | cons e es ih =>
    obtain ⟨t,u⟩ := e
    rw [Scoped,List.forall_mem_cons] at h
    have eq : Solution ((t,u) :: es) = fun σ =>
        subst σ t = subst σ u ∧ Solution es σ := by
      funext σ
      simp only [Solution,List.forall_mem_cons]
    rw [eq,scan]
    exact (compare_exact h.1.1 h.1.2).and (ih h.2)

end Fresh.Interval.Unify
