import Yulang.GeneralDeclarativeI65I74G21FirstVisibleAnchor544

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value evaluate)

abbrev VisibleSourceAnchor544 := (Nat × TyTerm Nat)

def readOriginalValueAnchor544 (vs : List AuthoredNominal) (i j k : Nat) :
    Option VisibleSourceAnchor544 := do
  let a ← vs[i]?
  let b ← vs[j]?
  if a.place ≠ b.place then none else
    match a.arguments[k]?,b.arguments[k]? with
    | some (.value (.var n)),some (.value rhs) =>
      if valueHasNoWrittenRowVariables543 rhs then some (n,rhs) else none
    | _,_ => none

theorem a_read_value_anchor_requires_no_written_row_variable544
    {vs : List AuthoredNominal} {i j k n : Nat} {rhs : TyTerm Nat}
    (read : readOriginalValueAnchor544 vs i j k = some (n,rhs)) :
    valueHasNoWrittenRowVariables543 rhs = true := by
  unfold readOriginalValueAnchor544 at read
  obtain ⟨a,ha,r⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨b,hb,r⟩ := Option.bind_eq_some_iff.mp r
  by_cases same : a.place ≠ b.place
  · simp [same] at r
  simp only [ite_eq_right same] at r
  split at r <;> try contradiction
  rename_i v t eqA eqB
  by_cases free : valueHasNoWrittenRowVariables543 t = true
  · have eq := Option.some.inj (by simpa [free] using r : some (v,t) = some (n,rhs))
    cases eq
    exact free
  · simp [free] at r

theorem an_original_visible_value_anchor_is_entailed_by_actual_same_place_values544
    {vs : List AuthoredNominal} {i j k n : Nat} {rhs : TyTerm Nat}
    (read : readOriginalValueAnchor544 vs i j k = some (n,rhs))
    (m : AuthoredAssignment541) (all : AuthoredViewAgreement540 m vs) :
    sameActualAuthoredValue544 (.var n) rhs m := by
  unfold readOriginalValueAnchor544 at read
  obtain ⟨a,ha,r⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨b,hb,r⟩ := Option.bind_eq_some_iff.mp r
  by_cases same : a.place ≠ b.place
  · simp [same] at r
  simp only [ite_eq_right same] at r
  split at r <;> try contradiction
  rename_i v t eqA eqB
  by_cases free : valueHasNoWrittenRowVariables543 t = true
  · have eq := Option.some.inj (by simpa [free] using r : some (v,t) = some (n,rhs))
    cases eq
    have pairEq := all a (List.mem_of_getElem? ha) b (List.mem_of_getElem? hb) (by simpa using same)
    have argEq := congrArg Value.arguments pairEq
    change a.arguments.map (evaluate m) = b.arguments.map (evaluate m) at argEq
    have atK := congrArg (fun l => l[k]?) argEq
    simp only [List.getElem?_map,eqA,eqB,Option.map_some,Option.some.injEq,evaluate,Sum.inl.injEq] at atK
    exact atK
  · simp [free] at r

theorem every_original_fit_checks_its_read_visible_value_anchor544
    {s : State} {i j k n : Nat} {rhs : TyTerm Nat}
    (read : readOriginalValueAnchor544 s.current.visible i j k = some (n,rhs))
    {m : Model} (fit : Fits s m) :
    sameActualAuthoredValue544 (.var n) rhs m.assignment :=
  an_original_visible_value_anchor_is_entailed_by_actual_same_place_values544 read m.assignment
    (an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _ m.authoredValues fit.1.2)

end Yulang.G21OriginalKind535
