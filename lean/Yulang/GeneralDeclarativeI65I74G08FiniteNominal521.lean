import Yulang.GeneralDeclarativeI65I74G08FixedGoal521

set_option maxHeartbeats 30000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open CandidateTape485
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessConstructorModes357 (readUse Mode)
open GeneralDeclarativeWitnessDeclaredState357 (Current observed)
open GeneralDeclarativeWitnessJoinedCheck357 (unaryCode found find_exact)
open GeneralDeclarationPatterns (normalize)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

theorem an_original_authored_nominal_observation_has_its_finite_exact_row521
    {s : Current} {place tag name payload : Nat}
    (stored : observed place tag name payload ∈ s.visible) :
    found s place tag name payload = true := by
  apply List.contains_iff_mem.mpr
  exact List.mem_map.mpr ⟨observed place tag name payload,stored,rfl⟩

def authoredUnaryCovariant521 : Mode → Bool
  | .declared ps => decide (ps = [⟨.value,.covariant⟩])
  | _ => false

theorem authored_unary_covariant_is_exact521 (m : Mode) :
    authoredUnaryCovariant521 m = true ↔ m = .declared [⟨.value,.covariant⟩] := by
  cases m <;> simp [authoredUnaryCovariant521]

/-- The wire supplies only two authored binder IDs and the whole
payload's current three positions. Every observation is read from
the existing native source view, never recovered by splitting arms. -/
def readFiniteNominalSource521 (p : FullProblem) (r : G08NominalReport521)
    (left right : Nat) (whole : Capture) : Option (G08NominalSource521 p r) := do
  let c := p.old.state.core.current
  if safe : checkRawDemandCycle496 c.ordinary p.old.root.demand = false then
    match atSeat : rosterCell485 p r.visible with
    | none => none
    | some (ordinal,d) =>
      if original : ordinal = r.raw ∧ r.occurrence = p.old.root.occurrence then
        let ⟨written,head⟩ ← originalListCell517 d.head r.argument
        let ⟨arg,input⟩ ← originalListCell517 p.old.root.demand.arguments r.argument
        let use ← readUse c.environment r.name 1
        if checked : authoredUnaryCovariant521 use.mode = true ∧ left ≠ right ∧
            normalize written = .variant r.tag (.join (.app r.name [.var left]) (.app r.name [.var right])) ∧
            found c arg.lower r.tag r.name whole.lower = true ∧
            found c arg.center r.tag r.name whole.center = true ∧
            found c arg.upper r.tag r.name whole.upper = true ∧
            r.centers = [(left,whole.center),(right,whole.center)] then
          some ⟨d,original.1 ▸ (roster_cell_reads_exactly_its_two_original_slots485 ..).mp atSeat,
            original.2,written,head,left,right,checked.2.1,checked.2.2.1,use,(authored_unary_covariant_is_exact521 _).mp checked.1,arg,input,whole,
            find_exact checked.2.2.2.1,find_exact checked.2.2.2.2.1,find_exact checked.2.2.2.2.2.1,
            checked.2.2.2.2.2.2,fun cyc => Bool.noConfusion (safe.symm.trans ((check_raw_demand_cycle_exact496 ..).mpr cyc))⟩
        else none
      else none
  else none

def checkFiniteNominal521 (p : FullProblem) (r : G08NominalReport521) (wire : List Nat) : Bool :=
  match wire with
  | [left,right,lo,mid,hi] => (readFiniteNominalSource521 p r left right ⟨lo,mid,hi⟩).isSome
  | _ => false

theorem an_original_nominal_source_judgment_reads_back_with_all_three_same_payload_positions521
    {p : FullProblem} {r : G08NominalReport521} (j : G08NominalSource521 p r) :
    readFiniteNominalSource521 p r j.firstBinder j.lastBinder j.whole = some j := by
  have root : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand = false :=
    Bool.eq_false_iff.mpr fun cyc => j.rawSafe ((check_raw_demand_cycle_exact496 ..).mp cyc)
  have seat := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr j.seat
  have written := original_list_cell_reifies_its_exact_position517 _ _ _ j.headAt
  have arg := original_list_cell_reifies_its_exact_position517 _ _ _ j.actual
  have use := RoutedNominalPoint456.actual_declared_use_is_readable456 j.use j.covariantMode
  have lo := an_original_authored_nominal_observation_has_its_finite_exact_row521 j.lower
  have mid := an_original_authored_nominal_observation_has_its_finite_exact_row521 j.center
  have hi := an_original_authored_nominal_observation_has_its_finite_exact_row521 j.upper
  have mode := (authored_unary_covariant_is_exact521 _).mpr j.covariantMode
  unfold readFiniteNominalSource521
  dsimp only
  rw [dite_eq_left root]
  split
  · rename_i none
    rw [seat] at none
    cases none
  · rename_i ordinal d uses
    rcases Prod.mk.inj (Option.some.inj (uses.symm.trans seat)) with ⟨rfl,rfl⟩
    cases j
    simp_all [Option.bind,bind]

theorem the_finite_nominal_clause_is_exact_for_the_fixed_independent_original_source521
    (p : FullProblem) (r : G08NominalReport521) :
    (∃ wire, checkFiniteNominal521 p r wire = true) ↔ Nonempty (G08NominalSource521 p r) := by
  constructor
  · rintro ⟨wire,yes⟩
    rcases wire with _|⟨l,_|⟨right,_|⟨lo,_|⟨mid,_|⟨hi,_|⟨extra,tail⟩⟩⟩⟩⟩⟩ <;>
      simp [checkFiniteNominal521] at yes
    exact ⟨(readFiniteNominalSource521 p r l right ⟨lo,mid,hi⟩).get yes⟩
  · rintro ⟨j⟩
    exact ⟨[j.firstBinder,j.lastBinder,j.whole.lower,j.whole.center,j.whole.upper],by
      simp [checkFiniteNominal521,an_original_nominal_source_judgment_reads_back_with_all_three_same_payload_positions521 j]⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
