import Goal.RecordDecision
import Goal.CloseWrittenType
import Goal.MonomorphicCtor
import Goal.Lexical

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphArrowDomain

open CloseWrittenType

private def refutation {n : Nat} : Bound (Fin n) := .accepts .unit .int

private theorem refutation_false {n : Nat} (a : Lexical.Assignment n) :
    ¬ Apply.Holds a (refutation : Bound (Fin n)) := by
  intro h
  have bad : Head.unit = Head.int ∨ False := h 0 .int (Or.inl rfl)
  exact bad.elim (by intro eq; cases eq) False.elim

/-- If the closed right domain is representable, contravariance on the
written arrows is one exact demand check, even when the left domain
contains unknowns. The atomic case uses its exact closed comparison. -/
def requirements {n : Nat} (left right : Ty (Fin n) .demand) : Option (List (Bound (Fin n))) := do
  let q ← close right
  let plan ← RecordDecision.domainPlan q
  match plan with
  | .represented r => some [.accepts (MonomorphicCtor.liftClosed r) left]
  | .impossible => some []
  | .atomic tree => do
    let p ← close left
    some (if (RecordDecision.DomainPlan.atomic tree).check p then [] else [refutation])

private theorem req_exact {n : Nat} (a : Lexical.Assignment n) (left right : Ty (Fin n) .demand)
    (rows : List (Bound (Fin n))) (known : requirements left right = some rows) :
    ArrowOrderExact.DomainOrder (left.subst a) (right.subst a) ↔
      ∀ b ∈ rows, Apply.Holds a b := by
  cases r : close right with
  | none => simp [requirements,r] at known
  | some q =>
    cases picked : RecordDecision.domainPlan q with
    | none => simp [requirements,r,picked] at known
    | some plan =>
      have precise := RecordDecision.chosen_domain_exact (left.subst a) q .unit .unit plan picked
      have domain :
          ArrowOrderExact.DomainOrder (left.subst a) (right.subst a) ↔
            plan.check (left.subst a) = true := by
        rw [closed_subst right q r a]
        constructor
        · intro pass
          exact (precise.mp ((ArrowOrderExact.subtype_iff _ _ _ _).mpr
            ⟨pass,Order.subtype_refl _⟩)).1
        · intro check
          exact ((ArrowOrderExact.subtype_iff _ _ _ _).mp
            (precise.mpr ⟨check,Order.subtype_refl _⟩)).1
      rw [domain]
      cases plan with
      | represented r0 =>
        have exact : [.accepts (MonomorphicCtor.liftClosed r0) left] = rows := by
          simpa [requirements,r,picked] using known
        subst rows
        simpa [RecordDecision.DomainPlan.check,Apply.Holds,MonomorphicCtor.subst_lift_closed]
          using GroundCheck.accepts_iff r0 (left.subst a)
      | impossible =>
        have exact : ([] : List (Bound (Fin n))) = rows := by simpa [requirements,r,picked] using known
        subst rows
        simp [RecordDecision.DomainPlan.check]
      | atomic tree =>
        cases l : close left with
        | none => simp [requirements,r,picked,l] at known
        | some p =>
          rw [closed_subst left p l a]
          by_cases yes : (RecordDecision.DomainPlan.atomic tree).check p = true
          · have exact : ([] : List (Bound (Fin n))) = rows := by
              simpa [requirements,r,picked,l,yes] using known
            subst rows
            simp [yes]
          · have exact : [refutation (n := n)] = rows := by
              simpa [requirements,r,picked,l,yes] using known
            subst rows
            simp only [yes,List.mem_singleton,forall_eq]
            exact ⟨fun h => Bool.noConfusion h,fun h => False.elim (refutation_false a h)⟩

theorem split_exact {n : Nat} (a : Lexical.Assignment n) (left right : Ty (Fin n) .demand)
    (p q : Ty (Fin n) .producer) (rows : List (Bound (Fin n)))
    (known : requirements left right = some rows) :
    Apply.Holds a (.subtype (.arrow left p) (.arrow right q)) ↔
      ∀ b ∈ (.subtype p q :: rows), Apply.Holds a b := by
  change Subtype (.arrow (left.subst a) (p.subst a)) (.arrow (right.subst a) (q.subst a)) ↔ _
  rw [ArrowOrderExact.subtype_iff,req_exact a left right rows known]
  constructor
  · rintro ⟨domain,codomain⟩ b written
    exact (List.mem_cons.mp written).elim (fun eq => eq ▸ codomain) (domain b)
  · intro model
    exact ⟨fun b seen => model b (List.mem_cons_of_mem _ seen),model _ List.mem_cons_self⟩

#print axioms split_exact

end Yulang.Goal.GraphArrowDomain
