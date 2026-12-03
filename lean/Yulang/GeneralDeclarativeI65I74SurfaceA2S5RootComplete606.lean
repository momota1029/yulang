import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootField606

/-! Apply the finite cover to the original pre-head source. Both the
computed result and its relational meaning are supplied from the
unchanged canonical preparation, with no ambient assignment input. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open DemandGate Payload
open Yulang.I107FixedGoals550

theorem unchanged_scoped_original_prehead_root_check_holds :
    ScopedOriginalPreHeadRootCheck606 := by
  intro b f q c auth call
  obtain ⟨p,seats,demand,roster,exactRoster,first,exactDemand⟩ :=
    unchanged_scoped_original_demand_before_heads_holds b f q c auth call
  cases demand with
  | none =>
    have root : readOriginalDemandRoot b q = some none := by simp [readOriginalDemandRoot,first]
    exact ⟨p,seats,none,none,roster,exactRoster,root,by simp [checkRoot,readCoverBit,root],exactDemand⟩
  | some d =>
    obtain ⟨p',seats',w,outer,roster',_,isSingle,written,root,exactOuter⟩ :=
      reached_original_demand_supplies_its_actual_prehead_root auth call first
    obtain ⟨eqP,eqS⟩ := Prod.mk.inj (Option.some.inj (roster.symm.trans roster'))
    have isOne : seats = [d.parent] := eqS.trans isSingle
    subst p'
    subst seats'
    cases outer with
    | named i k port =>
      have absent : readField b q = some none := by simp [readField,root]
      refine ⟨p,seats,_,some false,roster,exactRoster,root,
        by simp [checkRoot,readCoverBit,root,absent,ordinary_singleton_bit_decides_its_nonempty_self_arc],
        isOne,⟨w,written⟩,exactOuter,absent,?_⟩
      intro registry
      simpa only [ordinary_singleton_bit_decides_its_nonempty_self_arc] using
        ordinary_singleton_cover_decides_the_local_declared_strict_return (root := ordinaryPort d.itemPort) ⟨_,rfl⟩
          (a_ground_prehead_has_a_faithful_empty_ordinary_cover (p := d.itemPort)
            absent registry p.leastModel)
    | recordRoot i l entry port =>
      have actual := exact_prehead_record_supplies_its_real_field_and_endpoint_values
        written roster exactRoster root exactOuter
      have readStep := actual
      obtain ⟨_,step,_,_,_,_,_,_⟩ := readStep
      refine ⟨p,seats,_,some true,roster,exactRoster,root,
        by simp [checkRoot,readCoverBit,root,step,ordinary_singleton_bit_decides_its_nonempty_self_arc],
        isOne,⟨w,written⟩,exactOuter,actual,?_⟩
      intro registry
      simpa only [ordinary_singleton_bit_decides_its_nonempty_self_arc] using
        ordinary_singleton_cover_decides_the_local_declared_strict_return (root := ordinaryPort d.itemPort) ⟨_,rfl⟩
          (recovered_prehead_field_supplies_both_quotient_edge_directions actual registry)

/-- The result for an actual reached demand is exact, not a rule
turning source failure or no demand into a false return claim. -/
theorem original_computed_reached_root_has_its_declared_meaning
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {d : Demand} {outer : OuterRead} {flag : Bool}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (reached : readOriginalDemandRoot b q = some (some (d,outer)))
    (result : checkRoot b q = some (some flag)) :
    ∃ p seats, rosterOriginal b q = some (p,seats) ∧ ExactOriginalRoster b f q c p seats ∧
      ExactRootDecision b f q c p seats (some (d,outer)) (some flag) := by
  obtain ⟨p,seats,actual,checked,roster,exactRoster,read,run,meaning⟩ :=
    unchanged_scoped_original_prehead_root_check_holds b f q c auth call
  have ar := Option.some.inj (read.symm.trans reached)
  have rr := Option.some.inj (run.symm.trans result)
  subst actual
  subst checked
  exact ⟨p,seats,roster,exactRoster,meaning⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
