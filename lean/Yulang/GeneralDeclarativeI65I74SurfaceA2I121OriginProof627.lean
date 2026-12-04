import Yulang.GeneralDeclarativeI65I74SurfaceA2I121ProduceProof627

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121

def reportFrom (f : Document) (b : Release) (o : Outcome) : Report :=
  ⟨f.producerRow,f.consumerRow,b.root,b.left,b.right,o⟩

theorem not_true_is_false627 {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

set_option maxHeartbeats 3000000 in
theorem actual_producer_recovers_written_origins {f : Document} {b : Release}
    (run : produce f = some b) (outcome : Outcome) :
    ∃ x, AuthoredProducer f (reportFrom f b outcome) x ∧
      b = expectedRelease f (reportFrom f b outcome) x := by
  have proof := run
  unfold produce at proof
  repeat' (first
    | contradiction
    | (simp (config := { failIfUnchanged := true }) only [Option.bind_eq_bind,Option.bind_eq_some_iff] at proof)
    | split at proof
    | obtain ⟨_,_,proof⟩ := proof)
  all_goals
    rename_i src item tag hSrc itemPair hItem gTag i hRoot row d hRow head param hHead
      list l r hChildren outForm out rhs hOut rootRole hRole gRoot il hLeft ir hRight
      lp hLC rp hRC gReads name hName op hResult gBody
    have tagEq : tag = itemPair.2 := bne_eq_false_iff_eq.mp (not_true_is_false627 gTag)
    have rootGates :
        param = l.binder ∧ param = r.binder ∧ rootRole.assoc = some out ∧
        rootRole.returns = out ∧ d.method = rootRole.method := by
      simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq,and_assoc] using not_true_is_false627 gRoot
    obtain ⟨lb,rb,ra,rt,rm⟩ := rootGates
    have readGates :
        valueOf (assign l lp.2 ++ assign r rp.2) l.expectation = some lp.2 ∧
        valueOf (assign l lp.2 ++ assign r rp.2) r.expectation = some rp.2 := by
      simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq] using not_true_is_false627 gReads
    have bodyEq : d.body = .ctor name op.2 := bne_eq_false_iff_eq.mp (not_true_is_false627 gBody)
    have rootEx := (role_lookup_matches_authored_position623 _ _ _).mp hRole
    have tokenEx := (enum_lookup_matches_authored_position623 _ _ _ _).mp hItem
    have outputEx := (enum_lookup_matches_authored_position623 _ _ _ _).mp hResult
    rw [tagEq] at hSrc
    obtain ⟨ld,lr,lt,llit,hlD,hlRole,hlShape,hlMethod,hlAssoc,hlReturns,hlLit,hlOut,hlEnum⟩ :=
      (terminal_child_iff_written_literal623 _ _ _ _ _).mp hLC
    obtain ⟨rd,rr,rtag,rlit,hrD,hrRole,hrShape,hrMethod,hrAssoc,hrReturns,hrLit,hrOut,hrEnum⟩ :=
      (terminal_child_iff_written_literal623 _ _ _ _ _).mp hRC
    let x : ProducerOrigin :=
      ⟨item,itemPair.2,itemPair.1,d,ld,rd,rootRole,lr,rr,l,r,param,out,rhs,
        lp.1,rp.1,op.1,lp.2,rp.2,name,lt,rtag,op.2⟩
    have origin : AuthoredProducer f ⟨f.producerRow,f.consumerRow,i,il,ir,outcome⟩ x :=
      ⟨rfl,rfl,hSrc,tokenEx,(selected_roster_matches_source623 _ _ _).mp hRoot,
        (selected_roster_matches_source623 _ _ _).mp hLeft,
        (selected_roster_matches_source623 _ _ _).mp hRight,
        hRow,hlD,hrD,hHead,hChildren,lb.symm,rb.symm,hOut,rootEx,ra,rt,rm,
        hlRole,hrRole,hlAssoc,hrAssoc,hlReturns,hrReturns,hlMethod,hrMethod,hlShape,hrShape,
        hlOut,hrOut,⟨llit,hlLit⟩,⟨rlit,hrLit⟩,hlEnum,hrEnum,
        I120.executed_reads_are_authored626 _ _ _ _ _ _ readGates.1 readGates.2 hName,outputEx,bodyEq⟩
    refine ⟨x,origin,?_⟩
    exact Option.some.inj (run.symm.trans (actual_producer_reads_its_authored_fields origin))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
