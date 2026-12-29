import Yulang.SequenceSources

/-!
# Directed inputs to an equality dictionary (§6.2)

Dictionary lookup may itself request another dictionary, for example for
the elements of a list. A scalar inside that list does not supply the list
receiver. Use two distinct directed relations. The first includes dictionary
prerequisites. The second contains only edges that transmit possible values.

For the two coarse, disjoint classes of receiver heads, find whether there
is a consistent head at every requested position. The resolved relations
and classification of inputs are given. Distinctions within one class and
availability of a method for a particular type are separate checks.
-/
namespace Yulang.EqualityInputs

open SequenceSources (Edge Reached)

theorem origins (edges : List Edge) (roots : List Nat) (i : Nat) :
    Reached edges roots i ↔ ∃ j ∈ roots, Reached edges [j] i := by
  constructor
  · intro h
    induction h with
    | start h => exact ⟨_,h,.start (by simp)⟩
    | step _ edge ih =>
      obtain ⟨j,hj,path⟩ := ih
      exact ⟨j,hj,.step path edge⟩
  · rintro ⟨j,hj,h⟩
    induction h with
    | start h =>
      rw [List.mem_singleton.mp h]
      exact .start hj
    | step _ edge ih => exact .step ih edge

inductive Head where
  | scalar
  | structured

variable (requests suppliers : List Edge) (roots structures scalars : List Nat)

def Fits (head : Nat → Head) : Prop :=
  ∀ j, Reached requests roots j →
    (j ∈ structures → head j = .structured) ∧
    (∀ i ∈ scalars, Reached suppliers [j] i → head j = .scalar)

def Conflict : Prop :=
  ∃ j, Reached requests roots j ∧ j ∈ structures ∧
    ∃ i ∈ scalars, Reached suppliers [j] i

theorem fits_iff :
    (∃ head, Fits requests suppliers roots structures scalars head) ↔
    ¬ Conflict requests suppliers roots structures scalars := by
  constructor
  · rintro ⟨_,ok⟩ ⟨j,r,s,i,l,p⟩
    have h := ((ok j r).1 s).symm.trans ((ok j r).2 i l p)
    contradiction
  · intro safe
    refine ⟨fun j => if j ∈ structures then .structured else .scalar, ?_⟩
    intro j r
    exact ⟨fun sj => ite_eq_left sj,
      fun i l p => ite_eq_right fun s => safe ⟨j,r,s,i,l,p⟩⟩

/-- A new demand cannot resolve an existing incompatibility. -/
theorem persists {us vs : List Edge} {rs ss ls : List Nat}
    (extra : requests ⊆ us) (flow : suppliers ⊆ vs) (more : roots ⊆ rs)
    (s : structures ⊆ ss) (l : scalars ⊆ ls)
    (bad : Conflict requests suppliers roots structures scalars) : Conflict us vs rs ss ls := by
  have lift {e e' : List Edge} {a b : List Nat} {i : Nat}
      (inc : e ⊆ e') (start : a ⊆ b) (h : Reached e a i) : Reached e' b i := by
    induction h with
    | start h => exact .start (start h)
    | step _ edge ih => exact .step ih (inc edge)
  obtain ⟨j,r,sj,i,li,p⟩ := bad
  exact ⟨j,lift extra more r,s sj,i,l li,lift flow (fun _ h => h) p⟩

def check (selected : List Nat) (conflict : Bool) : Bool :=
  SequenceSources.check requests roots structures selected &&
    match SequenceSources.scan suppliers (selected.length + suppliers.length) selected [] with
    | none => false
    | some out => conflict == out.any scalars.contains

theorem check_iff (selected : List Nat) (conflict : Bool) :
    check requests suppliers roots structures scalars selected conflict = true ↔
      (∀ j, j ∈ selected ↔ Reached requests roots j ∧ j ∈ structures) ∧
      (conflict = true ↔ Conflict requests suppliers roots structures scalars) := by
  obtain ⟨out,ok,exactly⟩ := SequenceSources.complete suppliers selected
  rw [check,ok,Bool.and_eq_true,SequenceSources.check_iff]
  apply and_congr_right
  intro pick
  rw [beq_iff_eq, Bool.eq_iff_iff, List.any_eq_true]
  simp only [List.contains_iff_mem, exactly]
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨i,r,h⟩
    obtain ⟨j,m,p⟩ := (origins ..).mp r
    exact ⟨j,((pick j).mp m).1,((pick j).mp m).2,i,h,p⟩
  · rintro ⟨j,r,s,i,h,p⟩
    exact ⟨i,(origins ..).mpr ⟨j,(pick j).mpr ⟨r,s⟩,p⟩,h⟩

theorem uniform {selected : List Nat} {conflict : Bool}
    (ok : check requests suppliers roots structures scalars selected conflict = true) :
    conflict = false ↔ ∃ head, Fits requests suppliers roots structures scalars head := by
  rw [fits_iff, ← ((check_iff ..).mp ok).2, Bool.not_eq_true]

end Yulang.EqualityInputs
