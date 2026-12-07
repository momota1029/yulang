import Yulang.I143ProperOutputCap686

namespace Yulang.I143.C686.OutputDelivery
open Common (Row rowLe rowEmpty)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T branches accepts branchHolds)
open C685.ArrowShape (E O atStep probe_eq rowAll arg_of_bottom)
open C685.DeliverDecision (bottomLike canDeliver delivers_iff)
open RowObservation (rowFold)

private theorem bottom_all (t : T) (e : E) (a : T → T → Prop) (m : List Nat) (o : O)
    (h : bottomLike t = true) : MaskedProbeStep rowLe e a m t o := by
  induction t generalizing m with
  | bottom => cases o <;> trivial
  | union l r il ir =>
    simp only [bottomLike,Bool.and_eq_true] at h
    cases o <;> simp only [MaskedProbeStep] <;> first | trivial | exact ⟨il m h.1,ir m h.2⟩
  | inter l r il ir =>
    simp only [bottomLike,Bool.or_eq_true] at h
    cases o <;> simp only [MaskedProbeStep] <;>
      first | trivial | exact h.elim (fun m' => Or.inl (il m m')) (fun m' => Or.inr (ir m m'))
  | mask more t ih =>
    cases o <;> simp only [MaskedProbeStep] <;>
      first | trivial | exact ih (m ++ more) h
  | _ => contradiction

private theorem lift_shell (t : T) (e : E) (r : Nat) (m : List Nat) (o : O)
    (h : canDeliver t = true)
    (shell : MaskedProbeStep rowLe e (atStep r) [] (.arrow .bottom rowEmpty .bottom rowAll) o) :
    MaskedProbeStep rowLe e (atStep r) m t o := by
  induction t generalizing m with
  | bottom => cases o <;> trivial
  | union l r il ir =>
    simp only [canDeliver,Bool.and_eq_true] at h
    cases o <;> simp only [MaskedProbeStep] <;>
      first | trivial | exact ⟨il m h.1,ir m h.2⟩
  | inter l r il ir =>
    simp only [canDeliver,Bool.or_eq_true] at h
    cases o <;> simp only [MaskedProbeStep] <;>
      first | trivial | exact h.elim (fun m' => Or.inl (il m m')) (fun m' => Or.inr (ir m m'))
  | mask more t ih =>
    cases o <;> simp only [MaskedProbeStep] <;> first | trivial | exact ih (m ++ more) h
  | arrow a ri b ro =>
    cases o <;> simp only [MaskedProbeStep] at shell ⊢ <;> try exact shell
    · exact arg_of_bottom r _ _ shell
    · exact bottom_all b e _ [] _ h
    · exact Common.rowLe_trans shell (Common.rowEmpty_le _)
    · exact (fun p hp => shell p trivial)
  | _ => contradiction

def deliversEmpty (Q : T) : Prop :=
  canDeliver Q = true ∧ rowFold true (fun R => rowLe R rowEmpty) Q

theorem shell (Q : T) (r : Nat) :
    ProducerLeAt rowLe r Q (.arrow .bottom rowEmpty .bottom rowEmpty) ↔ deliversEmpty Q := by
  let e : E := ⟨fun _ => .top,fun _ => []⟩
  constructor
  · intro cmp
    have want : ProbeAt rowLe r e (.arrow .bottom rowEmpty .bottom rowEmpty : T) (.arrowResult .impossible) := by
      cases r <;> trivial
    have rowWant : ProbeAt rowLe r e (.arrow .bottom rowEmpty .bottom rowEmpty : T) (.arrowOutputRow rowEmpty) := by
      rw [probe_eq]
      exact Common.rowLe_refl _
    exact ⟨(delivers_iff Q e r).mp ((producerLeAt_iff_probe _ _ _).mp cmp e _ want),
      (RowObservation.out_probe Q e r rowEmpty).mp ((producerLeAt_iff_probe _ _ _).mp cmp e _ rowWant)⟩
  · rintro ⟨delivery,empty⟩
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro env o seen
    cases o with
    | arrowOutputRow a =>
      exact (RowObservation.out_probe Q env r a).mpr
        (RowObservation.mono true _ _ Q
          (fun R h => Common.rowLe_trans h (Common.rowEmpty_le a)) empty)
    | _ =>
      all_goals
        rw [probe_eq] at seen ⊢
        exact lift_shell Q env r [] _ delivery seen

def domains (d r : Nat) (Q : T) : Prop :=
  ∃ C ∈ branches Q, ∀ D ∈ C,
    SymbolicShell.Requirements D rowEmpty rowAll ∧ SymbolicDomain.shapeChecks D d r = true

theorem domains_exact (d r : Nat) (Q : T) :
    accepts r (Common.observeTy d C685.ArrowShape.weak) (branches Q) ↔ domains d r Q := by
  unfold accepts branchHolds domains
  constructor
  · rintro ⟨C,h,all⟩
    exact ⟨C,h,fun D mem => (SymbolicDomain.exact D rowAll d r).mp (all D mem)⟩
  · rintro ⟨C,h,all⟩
    exact ⟨C,h,fun D mem => (SymbolicDomain.exact D rowAll d r).mpr (all D mem)⟩

def checks (d r : Nat) (Q : T) : Prop :=
  deliversEmpty Q ∧ (if d = 0 ∨ r = 0 then True else domains (d-1) (r-1) Q)

theorem exact (d r : Nat) (Q : T) :
    ProducerLeAt rowLe r Q (Common.observeTy d C685.RankOne.candidate) ↔ checks d r Q := by
  cases d with
  | zero =>
    change ProducerLeAt rowLe r Q (.arrow .bottom rowEmpty .bottom rowEmpty) ↔ checks 0 r Q
    simpa only [checks,true_or,ite_true,and_true] using shell Q r
  | succ d =>
    rw [C685.RankOne.candSucc]
    cases r with
    | zero =>
      simp only [checks,Nat.succ_ne_zero,false_or,ite_true,and_true]
      rw [← shell Q 0,
        C682.NestedEnvelope.target_zero Q (Common.observeTy d C685.ArrowShape.weak) .bottom rowEmpty rowEmpty,
        C682.NestedEnvelope.target_zero Q .bottom .bottom rowEmpty rowEmpty]
    | succ r =>
      simp only [checks,Nat.succ_ne_zero,or_self,ite_false,Nat.add_sub_cancel]
      rw [← shell Q (r+1),← domains_exact]
      rw [C681.ResultView.target_full Q (Common.observeTy d C685.ArrowShape.weak) .bottom rowEmpty rowEmpty r,
        C681.ResultView.target_full Q .bottom .bottom rowEmpty rowEmpty r]
      constructor
      · rintro ⟨one,choose,two⟩
        refine ⟨⟨one,?_,two⟩,choose⟩
        obtain ⟨C,mem,h⟩ := choose
        refine ⟨C,mem,fun t mt => ?_⟩
        apply (producerLeAt_iff_probe _ _ _).mpr
        intro e o _
        exact CommonFinite.probeAt_bottom _ _
      · rintro ⟨⟨one,_,two⟩,choose⟩
        exact ⟨one,choose,two⟩

theorem proper (d r : Nat) (cap : Row) (miss : ∃ p, ¬ cap p) (Q : T)
    (capped : ProperOutputCap.Capped cap Q) :
    ProducerLeAt rowLe (r+1) Q (Common.observeTy (d+1) C685.RankOne.candidate) ↔
      deliversEmpty Q ∧ ProperOutputCap.decideBranch Q = true := by
  rw [exact]
  simp only [checks,Nat.succ_ne_zero,or_self,ite_false,Nat.add_sub_cancel]
  rw [← domains_exact]
  exact and_congr_right (fun _ => ProperOutputCap.branch_exact cap miss Q capped d r)

theorem output_clauses (Q : T) :
    deliversEmpty Q ↔ canDeliver Q = true ∧
      ∃ C ∈ RowDNF.forms true Q, ∀ R ∈ C, rowLe R rowEmpty := by
  unfold deliversEmpty
  exact and_congr_right (fun _ => RowDNF.exact true _ Q)

end Yulang.I143.C686.OutputDelivery
