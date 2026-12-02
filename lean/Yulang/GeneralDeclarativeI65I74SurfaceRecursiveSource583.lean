import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveCoalesced583
import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePrincipalPositive582

/-! Execute the already verified S2 lowerer once, then select the recursive
receipt at the actual operand's owner. Owner equality is sufficient because
the same source statement determines every field of the exact receipt. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582

def lowerWrittenRecursiveComponent (t : Tape) : Option ValueComponent := do
  let p ← Lower576.lower t
  match p.call.item with
  | .earlierReturn owner .. =>
    let r ← p.recs.find? (fun r => r.owner == owner)
    return componentOfPrefix p r
  | _ => none

private theorem same_owner_receipts_are_equal {f : File} {a b : RecTyping}
    (ha : WrittenRec f a) (hb : WrittenRec f b) (ho : a.owner = b.owner) :
    a = b := by
  obtain ⟨sa,ra,ia,wa,pa,aa,_,_,ga,ta,xa,_,ka⟩ := ha
  obtain ⟨sb,rb,ib,wb,pb,ab,_,_,gb,tb,xb,_,kb⟩ := hb
  have se : sa = sb := Option.some.inj (ia.symm.trans (ho ▸ ib))
  subst sb
  have re : ra = rb := Statement.recursive.inj (wa.symm.trans wb)
  subst rb
  cases a
  cases b
  simp_all

theorem actual_source_operand_selects_the_exact_written_receipt
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {r : RecTyping}
    (written : WrittenPayload f q c t p r) :
    lowerWrittenRecursiveComponent t = some (componentOfPrefix p r) := by
  obtain ⟨n,arg,_,item⟩ := written.sourceOperand
  have existsMatch : ∃ rr ∈ p.recs, (rr.owner == r.owner) = true :=
    ⟨r,written.recursiveEntry,by simp⟩
  obtain ⟨rr,hrr⟩ : ∃ rr, p.recs.find? (fun r' => r'.owner == r.owner) = some rr := by
    cases h : p.recs.find? (fun r' => r'.owner == r.owner) with
    | some rr => exact ⟨rr,rfl⟩
    | none =>
      obtain ⟨k,hk,tk⟩ := existsMatch
      exact False.elim ((List.find?_eq_none.mp h k hk) tk)
  have mem := List.mem_of_find?_eq_some hrr
  have eq : rr.owner = r.owner := by
    simpa using List.find?_some hrr
  have same := same_owner_receipts_are_equal
    ((written.prefixExact.recursiveDeclarations rr).mp mem)
    ((written.prefixExact.recursiveDeclarations r).mp written.recursiveEntry) eq
  subst rr
  simp [lowerWrittenRecursiveComponent,written.executablePrefix,item,hrr]

theorem frozen_surface_recursive_principal_goal_holds :
    SurfaceRecursivePrincipalGoal582 := by
  refine ⟨lowerWrittenRecursiveComponent,?_⟩
  intro f q c t p r _ _ _ raw
  exact ⟨componentOfPrefix p r, fromKnownCache (componentOfPrefix p r),
    actual_source_operand_selects_the_exact_written_receipt raw, rfl,rfl,rfl,rfl,
    component_of_written_payload_preserves_all_edges raw,
    component_of_written_payload_has_distinct_physical_nodes raw,
    actual_solver_gives_the_regular_principal_solution _⟩

open SurfaceA1Goal570.Positive Positive575 Keep575 Third575 S3.NominalWhere579

theorem both_real_recursive_calls_run_the_certified_frozen_goal :
    ∃ (lower : Tape → Option ValueComponent) (a : ValueComponent) (sShow sKeep : Scheme),
      lower (Emit574.emittedTape thirdFile 10) = some a ∧
      lower (Emit574.emittedTape captureFile 10) = some a ∧
      a.retSlot = 36 ∧ a.rhsSlot = 37 ∧ a.itemSlot = 43 ∧ a.nextLabel = labelKey "next" ∧
      RegularSolution a sShow ∧ RegularSolution a sKeep ∧
      read (Emit574.emittedTape thirdFile 10) = some [seedReceipt] ∧
      read (Emit574.emittedTape captureFile 10) = some [] :=
  both_real_recursive_calls_apply_the_entire_fixed_goal frozen_surface_recursive_principal_goal_holds

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
