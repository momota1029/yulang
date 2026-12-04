import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Lex627
import Yulang.GeneralDeclarativeI65I74SurfaceA2I121DemandOrigin627
import Yulang.GeneralDeclarativeI65I74SurfaceA2I121RealizeProof627

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121

set_option maxHeartbeats 3000000 in
theorem realized_report_inverts_to_written_source {f : Document} {q : Nat}
    {c : Report} {w : Wire} (run : realize f q = some (c,w)) :
    q = f.consumerRow ∧ ∃ x ds, Authored f c x ds := by
  unfold realize at run
  split at run
  · contradiction
  · rename_i gate
    have flags : q = f.consumerRow ∧ checkRecUse f = true := by
      simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq,Bool.not_eq_false']
        using not_true_is_false627 gate
    letI : Decidable (WrittenRecUse f) := by unfold WrittenRecUse; infer_instance
    have names : WrittenRecUse f := of_decide_eq_true flags.2
    refine ⟨flags.1,?_⟩
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨b,produceRun,r,readRun,g,graphRun,ps,pointRun,outRun⟩ := run
    obtain ⟨x,authRelease,releaseEq⟩ := actual_producer_recovers_written_origins produceRun c.outcome
    have bWritten := released_value_controls_the_actual_recursion_argument authRelease
    rw [releaseEq,bWritten] at readRun
    split at readRun
    · rename_i typed
      have readEq := Option.some.inj readRun
      subst r
      rw [actual_fresh_graph_is_the_written_shape] at graphRun
      have graphEq := Option.some.inj graphRun
      have graphEq' : g = expectedGraph f 1 := graphEq.symm
      subst g
      obtain ⟨ds,authDemands,points⟩ := actual_reads_recover_all_authored_demands _ _ pointRun
      have eqPoints : ps.flatten = authoredPoints ds := by rw [← points]; rfl
      have iss : b.issuer = ⟨f.producerRow,b.root⟩ := by
        have eq : b.issuer = (expectedRelease f (reportFrom f b c.outcome) x).issuer :=
          congrArg Release.issuer releaseEq
        exact eq
      have retEq := actual_returns_are_exact f ⟨f.producerRow,b.root⟩ ds authDemands
      have phase : (expectedRead f (reportFrom f b c.outcome) x).round = 1 := rfl
      rw [phase,eqPoints,iss,retEq] at outRun
      split at outRun
      · rename_i allRoot
        simp only [Option.bind_some,Option.bind_eq_some_iff] at outRun
        obtain ⟨k,win,done⟩ := outRun
        have eq := (Prod.mk.inj (Option.some.inj done)).1
        rw [flags.1] at eq
        change reportFrom f b (.kept k) = c at eq
        have id : c.outcome = .kept k := (congrArg Report.outcome eq).symm
        have originEq : reportFrom f b c.outcome = c := (congrArg (reportFrom f b) id).trans eq
        refine ⟨x,ds,⟨originEq ▸ authRelease,names,typed,authDemands,
          ?_⟩⟩
        rw [id]
        exact ⟨empty_returns_imply_only_root_positions (f:=f) (i:=⟨f.producerRow,b.root⟩) authDemands allRoot,
          (selected_roster_matches_source623 _ _ _).mp win⟩
      · rename_i someChild
        have eq := (Prod.mk.inj (Option.some.inj outRun)).1
        rw [flags.1] at eq
        change reportFrom f b .rejectedK2 = c at eq
        have id : c.outcome = .rejectedK2 := (congrArg Report.outcome eq).symm
        have originEq : reportFrom f b c.outcome = c := (congrArg (reportFrom f b) id).trans eq
        refine ⟨x,ds,⟨originEq ▸ authRelease,names,typed,authDemands,
          ?_⟩⟩
        rw [id]
        exact nonempty_returns_imply_a_written_child authDemands someChild
    · contradiction

theorem scoped_recursive_release_reverse (bytes : ByteArray) (q : Nat)
    (c : Report) (w : Wire) (h : checkOriginal bytes q c w = true) :
    ∃ f x ds, Canonical bytes q f ∧ Authored f c x ds ∧ ExactWire f c x ds w := by
  have run : (decodeDocument bytes >>= fun f => realize f q) = some (c,w) := of_decide_eq_true h
  obtain ⟨f,decoded,realized⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨same,x,ds,origin⟩ := realized_report_inverts_to_written_source realized
  rw [same] at realized
  have other := realized_source_has_the_authored_outcome origin
  have exactW : w = expectedWire f c x ds :=
    (Prod.mk.inj (Option.some.inj (realized.symm.trans other))).2
  exact ⟨f,x,ds,same.symm ▸ decoded_document_uses_actual_canonical_bytes decoded,origin,
    exactW.symm ▸ expected_wire_exact f c x ds⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
