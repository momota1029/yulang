import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectGates604

/-! A report carrying a demand always belongs to the exact original
call whose entry was read. The lexical where byte can be shared
across calls; it is not by itself an execution address. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
open S5 SurfaceA1Goal570
open GeneralDeclarationPatterns (Pattern)

def traceCallPort : Trace → Option (Nat × Nat)
  | .noChildHead d | .inspected d _ _ => some (d.callOwner,d.itemPort)
  | _ => none

theorem computed_demand_trace_has_the_original_call_and_item_port
    {b : ByteArray} {q : Nat} {t : Trace}
    (run : runOriginal b q = some t) :
    traceCallPort t = none ∨ traceCallPort t = some (q,itemType q) := by
  cases source : rosterOriginal b q with
  | none => simp [runOriginal,source] at run
  | some value =>
    obtain ⟨p,ss⟩ := value
    cases ss with
    | nil =>
      simp [runOriginal,source] at run
      subst t
      exact Or.inl rfl
    | cons s rest =>
      cases rest with
      | cons other tail =>
        simp [runOriginal,source] at run
        subst t
        exact Or.inl rfl
      | nil =>
        cases root : readUniqueRootOriginal b q with
        | none => simp [runOriginal,source,root] at run
        | some rootData =>
          obtain ⟨z,row⟩ := rootData
          by_cases same : z = s
          · subst z
            cases req : row.declaration.requirements with
            | nil =>
              simp [runOriginal,source,root,req] at run
              subst t
              exact Or.inl rfl
            | cons cl tail =>
              cases tail with
              | cons more xs => simp [runOriginal,source,root,req] at run
              | nil =>
                cases aa : cl.arguments with
                | nil => simp [runOriginal,source,root,req,aa] at run
                | cons a later =>
                  cases later with
                  | cons a' ars => simp [runOriginal,source,root,req,aa] at run
                  | nil =>
                    cases a with
                    | app | record | variant | join => simp [runOriginal,source,root,req,aa] at run
                    | var slot =>
                      cases oo : cl.outputs with
                      | nil => simp [runOriginal,source,root,req,aa,oo] at run
                      | cons out tail =>
                        cases tail with
                        | cons next es => simp [runOriginal,source,root,req,aa,oo] at run
                        | nil =>
                          by_cases rhs : slot = key s.implOwner
                          · cases hs : collectChildHeads p.declarations cl.role with
                            | nil =>
                              simp [runOriginal,source,root,req,aa,oo,rhs,hs] at run
                              subst t
                              exact Or.inr rfl
                            | cons h rest =>
                              cases observed : readPreparedOuter p q with
                              | none => simp [runOriginal,source,root,req,aa,oo,rhs,hs,observed] at run
                              | some read =>
                                simp [runOriginal,source,root,req,aa,oo,rhs,hs,observed] at run
                                subst t
                                exact Or.inr rfl
                          · simp [runOriginal,source,root,req,aa,oo,rhs] at run
          · simp [runOriginal,source,root,same] at run

theorem demand_bearing_trace_cannot_be_reused_at_another_original_call
    {b : ByteArray} {q q' : Nat} {t : Trace} {a : Nat × Nat}
    (different : q ≠ q') (computed : runOriginal b q = some t)
    (demand : traceCallPort t = some a) :
    checkOriginalTrace b q' t = false := by
  cases checked : checkOriginalTrace b q' t with
  | false => rfl
  | true =>
    have elsewhere := checking_original_trace_requires_exact_computed_head_and_order.mp checked
    have one := computed_demand_trace_has_the_original_call_and_item_port computed
    have two := computed_demand_trace_has_the_original_call_and_item_port elsewhere
    rw [demand] at one two
    rcases one with im | one
    · contradiction
    rcases two with im | two
    · contradiction
    have same := congrArg Prod.fst (Option.some.inj (one.symm.trans two))
    exact False.elim (different same)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
