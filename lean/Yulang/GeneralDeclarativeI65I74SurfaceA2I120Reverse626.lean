import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Forward626
import Yulang.GeneralDeclarativeI65I74SurfaceA2I120AcceptedFile626

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
namespace I120
open SurfaceA1Goal570 (receiverType itemType)

private theorem not_true_false626 {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

set_option maxHeartbeats 3200000 in
theorem realized_literal_has_authored626 {f : File} {q : Nat} {c : Claim} {w : Wire}
    (h : realize f q = some (c,w)) :
    ∃ x, AuthoredCompletedRelease120 f q c x ∧ OriginalAfterRead622 f c x := by
  obtain ⟨hq,hlen,_,_⟩ := completed_file_shape626 h
  have hqf : q < f.length := by omega
  have stem := fun item => stem_cannot_already_know_consumer626 q item hq
  unfold realize at h
  repeat' (first
    | contradiction
    | (simp (config := { failIfUnchanged := true }) only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h)
    | (simp (config := { failIfUnchanged := true }) only [stem] at h)
    | split at h
    | obtain ⟨_,_,h⟩ := h)
  all_goals
    rename_i gate decls rowP a hpCall recvP item tag hpRecv rowQ b hqCall recvQ binding hqRecv gBind
      itemPair hItemEnum gTag i hRoot rowD d hD head v hHead children l r hChildren
      outForm out rhs hOut rootRole hRootRole gRoot il hLeft ir hRight
      lp hLC rp hRC gReads name hName op hOEnum gBody solved hSolve
      ground read hRead enum afterName afterTag hAfter k hNext rowK kd hK body lit hLit kr hKR gNext
    have ⟨bindEq,bindOK⟩ : binding = a.binding ∧ noConflictingBinder f (q-1) binding = true := by
      simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq,Bool.not_eq_false'] using not_true_false626 gBind
    have tagEq : tag = itemPair.2 := bne_eq_false_iff_eq.mp (not_true_false626 gTag)
    have rootGates :
        v = l.binder ∧ v = r.binder ∧ rootRole.assoc = some out ∧
        rootRole.returns = out ∧ d.method = rootRole.method := by
      simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq,and_assoc] using not_true_false626 gRoot
    obtain ⟨lb,rb,ra,rt,rm⟩ := rootGates
    have readGates :
        valueOf (assign l lp.2 ++ assign r rp.2) l.expectation = some lp.2 ∧
        valueOf (assign l lp.2 ++ assign r rp.2) r.expectation = some rp.2 := by
      simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq] using not_true_false626 gReads
    have bodyEq : d.body = .ctor name op.2 := bne_eq_false_iff_eq.mp (not_true_false626 gBody)
    have nextGates : kd.children = [] ∧ kd.output = none ∧ kd.method = kr.method ∧
        kr.assoc = none ∧ kr.returns = "str" := by
      simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq,Bool.not_eq_false',and_assoc]
        using not_true_false626 gNext
    obtain ⟨kc,ko,km,ka,kt⟩ := nextGates
    have hi : i < f.length := by
      by_cases lt : i < f.length
      · exact lt
      · have nope : f[i]? = none := List.getElem?_eq_none (by omega)
        rw [nope] at hD
        contradiction
    obtain ⟨_,_,expected,hs,hrd,_,_,_⟩ :=
      post_write_ground_replay623 f i (q-1) q itemPair.1 lp.1 rp.1 op.1 d l r out rhs hi (by omega) hqf
    have stateEq : solved = expected := Option.some.inj (hSolve.symm.trans hs)
    rw [stateEq,hrd] at hRead
    have readEq : read = op.1 := I118.Ground.nominal.inj (Option.some.inj hRead).symm
    have enumOut := (enum_lookup_matches_authored_position623 _ _ _ _).mp hOEnum
    rw [readEq,enumOut.1] at hAfter
    have nameEq : name = afterName := (Row.enum.inj (Option.some.inj hAfter)).1
    have winNext : Wins f (.next b.method name) k :=
      (selected_roster_matches_source623 _ _ _).mp (nameEq ▸ hNext)
    have rex := (role_lookup_matches_authored_position623 _ _ _).mp hRootRole
    have kex := (role_lookup_matches_authored_position623 _ _ _).mp hKR
    have ox := (enum_lookup_matches_authored_position623 _ _ _ _).mp hItemEnum
    have exbind : OnlyBinding f (q-1) a.binding :=
      (no_conflicting_binder_matches_original623 _ _ _).mp (bindEq ▸ bindOK)
    rw [bindEq] at hqRecv
    rw [tagEq] at hpRecv
    obtain ⟨ld,lr,lt,llit,hlD,hlRole,hlShape,hlMethod,hlAssoc,hlReturns,hlLit,hlOut,hlEnum⟩ :=
      (terminal_child_iff_written_literal623 _ _ _ _ _).mp hLC
    obtain ⟨rd,rr,rtag,rlit,hrD,hrRole,hrShape,hrMethod,hrAssoc,hrReturns,hrLit,hrOut,hrEnum⟩ :=
      (terminal_child_iff_written_literal623 _ _ _ _ _).mp hRC
    let x : OriginalRelease :=
      ⟨a,b,item,itemPair.2,itemPair.1,d,ld,rd,kd,rootRole,lr,rr,kr,l,r,v,out,rhs,
        lp.1,rp.1,op.1,lp.2,rp.2,name,lt,rtag,op.2,lit⟩
    refine ⟨x,⟨?_,⟨llit,hlLit⟩,⟨rlit,hrLit⟩⟩,?_⟩
    · exact ⟨rfl,rfl,hpCall,hqCall,hpRecv,hqRecv,exbind,ox,
        (selected_roster_matches_source623 _ _ _).mp hRoot,
        (selected_roster_matches_source623 _ _ _).mp hLeft,
        (selected_roster_matches_source623 _ _ _).mp hRight,
        hD,hlD,hrD,hHead,hChildren,lb.symm,rb.symm,hOut,
        rex,ra,rt,rm,hlRole,hrRole,hlAssoc,hrAssoc,hlReturns,hrReturns,
        hlMethod,hrMethod,hlShape,hrShape,hlOut,hrOut,hlEnum,hrEnum,
        executed_reads_are_authored626 _ _ _ _ _ _ readGates.1 readGates.2 hName,enumOut,bodyEq⟩
    · exact ⟨winNext,hK,kex,ka,kt,km,ko,kc,hLit⟩

theorem scoped_literal_terminal_reverse626 (bytes : ByteArray) (q : Nat)
    (c : Claim) (w : Wire) (h : checkOriginal bytes q c w = true) :
    ∃ f x, CanonicalSource bytes f q ∧ AuthoredCompletedRelease120 f q c x ∧
      OriginalAfterRead622 f c x ∧ ExactReleaseWire622 f c x w := by
  have run : (decode bytes >>= fun f => realize f q) = some (c,w) := of_decide_eq_true h
  obtain ⟨f,decoder,execute⟩ := Option.bind_eq_some_iff.mp run
  have src := decoded_and_realized_are_canonical626 decoder execute
  obtain ⟨x,auth,next⟩ := realized_literal_has_authored626 execute
  have produced := authored_literal_realizes626 src auth next
  have eq : w = report626 f c x := (Prod.mk.inj (Option.some.inj (execute.symm.trans produced))).2
  exact ⟨f,x,src,auth,next,eq ▸ report_is_exact626 f c x⟩

theorem scoped_canonical_literal_terminal_release_holds626 :
    ScopedCanonicalLiteralTerminalReleaseI120 := by
  intro bytes q
  exact ⟨scoped_literal_terminal_forward626 bytes q,scoped_literal_terminal_reverse626 bytes q⟩

end I120
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
