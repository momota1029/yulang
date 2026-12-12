import Goal.JoinedRecordChecksC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphArrowDomainChecksC712

/-- The left domain is genuinely symbolic; the fixed right-hand record
gives a closed producer against which to check it. -/
abbrev symbolicDomain : Scheme := ⟨3,
  [.subtype (.arrow (.param 0) (.param 1))
      (.arrow (.record (.cons 4 .unit .nil)) (.param 2)),
   .subtype .int (.param 1), .subtype (.param 2) .int],.param 2⟩

def force (need : Demand) : Scheme := ⟨2,
  [.subtype (.arrow .int (.param 0))
    (.arrow (MonomorphicCtor.liftClosed need) (.param 1)),
   .subtype .unit (.param 0), .subtype (.param 1) .unit],.param 1⟩

abbrev splitAtom : Demand := .inter .int .bool

#guard GraphNormalize.decision symbolicDomain == some true
#guard GraphNormalize.decision (force .bool) == some false
#guard GraphNormalize.decision (force splitAtom) == some true

-- With an inhabited right domain, a missing record field remains false
-- even when the two type outputs happen to agree.
abbrev missingInInput : Scheme := ⟨1,
  [.subtype (.arrow (.record (.cons 2 .int .nil)) (.param 0))
    (.arrow (.record (.cons 1 .int .nil)) (.param 0))],.param 0⟩

#guard GraphNormalize.decision missingInInput == some false

theorem symbolic_record_domain_has_model : ∃ t, symbolicDomain.Instance t := by
  let base (i : Fin 3) : MonoTy := if i.val = 0 then .record (.cons 4 .unit .nil) else .int
  let a : Lexical.Assignment 3 := fun p i =>
    match p with
    | .producer => base i
    | .demand => PolarView.demandView (base i)
  refine ⟨.int,a,fun i => PolarView.demandView_guarantees (base i),?_,rfl⟩
  intro row member
  simp only [symbolicDomain,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> exact Order.subtype_refl _

theorem rigid_mismatch_has_no_model : ¬ ∃ t, (force .bool).Instance t :=
  GraphNormalize.no_has_no_model _ rfl

#print axioms symbolic_record_domain_has_model
#print axioms rigid_mismatch_has_no_model

end Yulang.Goal.GraphArrowDomainChecksC712
