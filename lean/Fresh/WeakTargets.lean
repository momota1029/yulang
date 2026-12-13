import Fresh.WeakShape

/-! A weak center has no fixed target at EOF unless at least one use
    fixes it. Conflicting point demands reject in every processing order.
    Ground types at this boundary use canonical identities. -/
namespace Fresh.Weak
open Mono (Index)
open Mono.Index (height)
variable {T : Type}

def Exact (ds : List (Nat × T)) (e : Nat → Option T) :=
  ∀ i t, e i = some t ↔ (i,t) ∈ ds

theorem unique {ds : List (Nat × T)} {e f} (he : Exact ds e) (hf : Exact ds f) :
    e = f := by
  funext i
  cases a : e i with
  | some t => exact ((hf ..).mpr ((he ..).mp a)).symm
  | none =>
    cases b : f i with
    | none => rfl
    | some t => exact a.symm.trans ((he ..).mpr ((hf ..).mp b))

def solve [DecidableEq T] (w : Index T) : List (Nat × T) → Option (Index T) × Nat
  | [] => (some w,0)
  | (i,t)::ds =>
    let r := w.readMetered i
    match r.1 with
    | some a =>
      if a = t then
        let next := solve w ds
        (next.1,r.2 + next.2)
      else (none,r.2)
    | none =>
      let add := w.writeMetered i t
      let next := solve add.1 ds
      (next.1,r.2 + (add.2 + next.2))

def Extends (w : Index T) (ds : List (Nat × T)) (e : Nat → Option T) :=
  ∀ i t, e i = some t ↔ w.read i = some t ∨ (i,t) ∈ ds

theorem insert (w : Index T) (i t ds e) (fresh : w.read i = none) :
    Extends w ((i,t)::ds) e ↔ Extends (w.write i t) ds e := by
  apply forall_congr'
  intro j
  apply forall_congr'
  intro a
  by_cases eq : j = i
  · subst j; simp [fresh,eq_comm]
  · simp [eq]

theorem repeated (w : Index T) (i t ds e) (old : w.read i = some t) :
    Extends w ((i,t)::ds) e ↔ Extends w ds e := by
  apply forall_congr'
  intro j
  apply forall_congr'
  intro a
  by_cases eq : j = i
  · subst j; simp [old,eq_comm]
  · simp [eq]

variable [DecidableEq T]

theorem exact_from (w : Index T) (ds e) :
    (∃ out, (solve w ds).1 = some out ∧ out.read = e) ↔ Extends w ds e := by
  induction ds generalizing w with
  | nil =>
    constructor
    · rintro ⟨_,h,rfl⟩
      cases h
      simp [Extends]
    · intro h
      refine ⟨w,rfl,?_⟩
      funext i
      cases a : e i with
      | none =>
        cases b : w.read i with
        | none => rfl
        | some => exact ((h ..).mpr (.inl b)).symm.trans a
      | some => exact ((h ..).mp a).resolve_right (by simp)
  | cons x ds ih =>
    obtain ⟨i,t⟩ := x
    simp only [solve,Index.readMetered_fst,Index.writeMetered_eq]
    cases old : w.read i with
    | none => exact (ih _).trans (insert _ _ _ _ _ old).symm
    | some a =>
      by_cases eq : a = t
      · subst a
        simpa only [↓reduceIte] using (ih w).trans (repeated _ _ _ _ _ old).symm
      · simp only [eq,↓reduceIte,reduceCtorEq,false_and,exists_false, false_iff]
        intro ok
        exact eq (Option.some.inj (((ok i a).mpr (.inl old)).symm.trans
          ((ok i t).mpr (.inr (.head _)))))

def targets (ds : List (Nat × T)) := (solve .empty ds).1

theorem targets_exact (ds : List (Nat × T)) (e) :
    (∃ out, targets ds = some out ∧ out.read = e) ↔ Exact ds e := by
  simpa [targets,Exact,Extends] using exact_from .empty ds e

theorem stable {ds es : List (Nat × T)} (same : ∀ p, p ∈ ds ↔ p ∈ es) (e) :
    (∃ out, targets ds = some out ∧ out.read = e) ↔
    (∃ out, targets es = some out ∧ out.read = e) := by
  simp only [targets_exact,Exact,same]

theorem cost (w : Index T) (ds) :
    (solve w ds).2 ≤ (ds.map fun d => 2 * height d.1).sum := by
  induction ds generalizing w with
  | nil => exact Nat.le_refl _
  | cons x ds ih =>
    obtain ⟨i,t⟩ := x
    have h := w.readCost_le i
    unfold Index.readCost at h
    simp only [solve,List.map_cons,List.sum_cons,Index.writeMetered_eq]
    split
    · have := ih w
      split <;> dsimp only <;> omega
    · have := ih (w.write i t)
      dsimp only
      omega

end Fresh.Weak
