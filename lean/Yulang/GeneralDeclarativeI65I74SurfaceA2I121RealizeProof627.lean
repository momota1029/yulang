import Yulang.GeneralDeclarativeI65I74SurfaceA2I121DemandProof627

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121

def expectedWire (f : Document) (c : Report) (x : ProducerOrigin)
    (ds : List (Seat × List Point)) : Wire :=
  ⟨expectedRelease f c x,expectedRead f c x,expectedGraph f 1,
    roster f.registry (.root f.consumer.method),authoredPoints ds,
    (authoredPoints ds).filterMap (writtenReturn f ⟨f.producerRow,c.releaseRoot⟩)⟩

theorem expected_wire_exact (f : Document) (c : Report) (x : ProducerOrigin)
    (ds : List (Seat × List Point)) : ExactWire f c x ds (expectedWire f c x ds) :=
  ⟨expected_release_exact _ _ _,expected_read_exact _ _ _,expected_graph_exact _,
    roster_matches_authored_order623 _ _,rfl,rfl⟩

theorem realized_source_has_the_authored_outcome {f : Document} {c : Report}
    {x : ProducerOrigin} {ds : List (Seat × List Point)} (h : Authored f c x ds) :
    realize f f.consumerRow = some (c,expectedWire f c x ds) := by
  letI : Decidable (WrittenRecUse f) := by unfold WrittenRecUse; infer_instance
  have rc : checkRecUse f = true := by unfold checkRecUse; exact decide_eq_true h.names
  have rel := actual_producer_reads_its_authored_fields h.release
  have read := actual_release_read_refreshes_the_written_argument h.release h.annotation
  have g := actual_fresh_graph_is_the_written_shape f (expectedRead f c x)
  change freshGraph f (expectedRead f c x) = some (expectedGraph f 1) at g
  have ds' := actual_demands_replay f 1 ds h.demands
  have returns := actual_returns_are_exact f ⟨f.producerRow,c.releaseRoot⟩ ds h.demands
  have flat : (ds.map Prod.snd).flatten = authoredPoints ds := rfl
  unfold realize
  simp only [bne_self_eq_false,rc,Bool.not_true,Bool.or_self,rel,read,g,ds',
    Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,ite_false]
  rw [flat]
  have issuer : (expectedRelease f c x).issuer = ⟨f.producerRow,c.releaseRoot⟩ := rfl
  rw [issuer,returns]
  have origins := h.release.producer
  have use := h.release.consumer
  cases c with
  | mk p q i l r out =>
    change p = f.producerRow at origins
    change q = f.consumerRow at use
    subst p
    subst q
    cases out with
    | kept k =>
      have ho : AuthoredOutcome f ds (.kept k) := h.outcome
      obtain ⟨roots,wins⟩ := ho
      have empty := returns_are_empty_when_only_outer_roots (f:=f) (i:=⟨f.producerRow,i⟩) roots
      have select := (selected_roster_matches_source623 _ _ _).mpr wins
      simp only [empty,select,List.isEmpty_nil,Option.bind_some,
        expectedWire]
      rfl
    | rejectedK2 =>
      have ho : AuthoredOutcome f ds .rejectedK2 := h.outcome
      have nonempty := returns_are_nonempty_at_a_written_where (f:=f) (i:=⟨f.producerRow,i⟩) ho
      simp only [nonempty,expectedWire]
      rfl

theorem decoded_and_authored_checks_the_expected_wire
    {bytes : ByteArray} {f : Document} {c : Report} {x : ProducerOrigin}
    {ds : List (Seat × List Point)} (d : decodeDocument bytes = some f) (h : Authored f c x ds) :
    checkOriginal bytes f.consumerRow c (expectedWire f c x ds) = true := by
  simp only [checkOriginal,d,Option.bind_eq_bind,Option.bind_some,
    realized_source_has_the_authored_outcome h,decide_true]

theorem decode_and_authored_source_make_an_exact_accepted_report
    {bytes : ByteArray} {f : Document} {c : Report} {x : ProducerOrigin}
    {ds : List (Seat × List Point)} (d : decodeDocument bytes = some f) (h : Authored f c x ds) :
    ∃ w, ExactWire f c x ds w ∧ checkOriginal bytes f.consumerRow c w = true := by
  refine ⟨expectedWire f c x ds,expected_wire_exact _ _ _ _,?_⟩
  simp only [checkOriginal,d,Option.bind_eq_bind,Option.bind_some,
    realized_source_has_the_authored_outcome h,decide_true]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
