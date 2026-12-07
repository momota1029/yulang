import Yulang.I143HeadProjection688

/-! Adaptive meets are sound for distinct known outer heads. Structural
observations can be sent to their sole possible supplier, while role
observations are preserved independently of the payload. The dual union
under a lower comparison has only shared head probes. -/
namespace Yulang.I143.C688.HeadedLattice
open Common (Ty Row rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags)
open C685.ArrowShape (O E atStep probe_eq)
open C685.DeliverDecision (bottomLike)
open ProducerContextual (Head)
open HeadProjection (project testHead restricted)
open C679.NoFiniteProbes (tagged)
open PolarEnvelope (Cert)

structure Root (D : T) (h : Head) (r : Nat) where
  role : ∀ e k, ProbeAt rowLe r e D (.role k) ↔ h ∈ e.roles k
  structural : ∀ e o k, testHead o = some k → ProbeAt rowLe r e D o → k = h
  not_impossible : ∀ e, ¬ ProbeAt rowLe r e D .impossible

theorem realArrow (A B : T) (i o : Row) (r : Nat) : Root (.arrow A i B o) .arrow r where
  role e k := by rw [probe_eq]; rfl
  structural e p k found yes := by
    cases p <;> simp only [testHead,Option.some.injEq] at found <;> try contradiction
    all_goals first | exact found.symm | (rw [probe_eq] at yes; cases yes)
  not_impossible e := by rw [probe_eq]; exact id

theorem realVariant (l : Nat) (P : T) (r : Nat) : Root (.variant l P) (.variant l) r where
  role e k := by rw [probe_eq]; rfl
  structural e p k found yes := by
    cases p <;> simp only [testHead,Option.some.injEq] at found <;> try contradiction
    all_goals rw [probe_eq] at yes
    all_goals first | contradiction | exact found.symm.trans (congrArg Head.variant yes.1.symm)
  not_impossible e := by rw [probe_eq]; exact id

def keep (h : Head) : Head → Bool := fun q => decide (q = h)

private theorem meet_no_bottom (Q A B : T) (h j : Head) (r : Nat) (x : Root A h r) (y : Root B j r)
    (rel : ProducerLeAt rowLe r (.inter A B) Q) : bottomLike Q = false := by
  cases c : bottomLike Q
  · rfl
  · let e : E := ⟨fun _ => .top,fun _ => []⟩
    have cmp := (C686.RootExtrema.bottom_exact Q r).mpr c
    have result := (producerLeAt_iff_probe _ _ _).mp rel e .impossible
      ((producerLeAt_iff_probe _ _ _).mp cmp e .impossible (CommonFinite.probeAt_bottom _ _))
    exact False.elim (((CommonFinite.probeAt_inter _ _ _ _).mp result).elim (x.not_impossible e) (y.not_impossible e))

theorem take_left (Q A B : T) (h j : Head) (r : Nat) (diff : h ≠ j)
    (x : Root A h r) (y : Root B j r) (rel : ProducerLeAt rowLe r (.inter A B) Q) :
    ProducerLeAt rowLe r A (project (keep h) Q) := by
  have no := meet_no_bottom Q A B h j r x y rel
  have compare := (producerLeAt_iff_probe _ _ _).mp rel
  have take (e : E) (p : O) (k : Head) (found : testHead p = some k)
      (vis : ProbeAt rowLe r e (project (keep h) Q) p) : ProbeAt rowLe r e A p := by
    by_cases same : k = h
    · have yes : keep h k = true := decide_eq_true same
      have vis0 : ProbeAt rowLe r e Q p := by
        rw [probe_eq] at vis ⊢
        exact (HeadProjection.selected _ _ _ _ _ _ k found yes).mp vis
      rcases (CommonFinite.probeAt_inter _ _ _ _).mp (compare e p vis0) with take | wrong
      · exact take
      · exact False.elim (diff (same.symm.trans (y.structural e p k found wrong)))
    · have bad : keep h k = false := decide_eq_false same
      rw [probe_eq] at vis
      have contradiction := (HeadProjection.excluded _ _ _ _ _ _ k found bad).mp vis
      rw [no] at contradiction
      cases contradiction
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o seen
  cases o with
  | trivial => exact CommonFinite.probeAt_trivial _ _
  | impossible =>
    have noProject : bottomLike (project (keep h) Q) = false := (HeadProjection.bottom_exact _ _).trans no
    exact False.elim (HeadProjection.impossible_not _ _ _ noProject seen)
  | role k =>
    let on := restricted e (keep h)
    have old := (HeadProjection.selected_role _ _ _ _ _).mp seen
    rcases (CommonFinite.probeAt_inter _ _ _ _).mp (compare on (.role k) old) with take | wrong
    · exact HeadProjection.unproject_role _ _ _ _ _ take
    · have m := (y.role on k).mp wrong
      have t := (List.mem_filter.mp m).2
      exact False.elim (diff (of_decide_eq_true t).symm)
  | _ => all_goals exact take e _ _ rfl seen

theorem take_right (Q A B : T) (h j : Head) (r : Nat) (diff : h ≠ j)
    (x : Root A h r) (y : Root B j r) (rel : ProducerLeAt rowLe r (.inter A B) Q) :
    ProducerLeAt rowLe r B (project (keep j) Q) := by
  apply take_left Q B A j h r (Ne.symm diff) y x
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o seen
  exact (CommonFinite.probeAt_inter _ _ _ _).mpr
    (((CommonFinite.probeAt_inter _ _ _ _).mp ((producerLeAt_iff_probe _ _ _).mp rel e o seen)).symm)

theorem rebuild (Q A B A' B' : T) (h j : Head) (r : Nat)
    (oldA : Root A h r) (oldB : Root B j r) (newA : Root A' h r) (newB : Root B' j r)
    (prior : ProducerLeAt rowLe r (.inter A B) Q)
    (a : ProducerLeAt rowLe r A' (project (keep h) Q))
    (b : ProducerLeAt rowLe r B' (project (keep j) Q)) :
    ProducerLeAt rowLe r (.inter A' B') Q := by
  have use := (producerLeAt_iff_probe _ _ _).mp prior
  have rebuildTest (e : E) (o : O) (k : Head) (found : testHead o = some k) (seen : ProbeAt rowLe r e Q o) :
      ProbeAt rowLe r e (.inter A' B') o := by
    apply (CommonFinite.probeAt_inter _ _ _ _).mpr
    rcases (CommonFinite.probeAt_inter _ _ _ _).mp (use e o seen) with left | right
    · have yes : keep h k = true := decide_eq_true (oldA.structural e o k found left)
      have tmp : ProbeAt rowLe r e (project (keep h) Q) o := by
        rw [probe_eq] at seen ⊢
        exact (HeadProjection.selected _ _ _ _ _ _ _ found yes).mpr seen
      exact Or.inl ((producerLeAt_iff_probe _ _ _).mp a e o tmp)
    · have yes : keep j k = true := decide_eq_true (oldB.structural e o k found right)
      have tmp : ProbeAt rowLe r e (project (keep j) Q) o := by
        rw [probe_eq] at seen ⊢
        exact (HeadProjection.selected _ _ _ _ _ _ _ found yes).mpr seen
      exact Or.inr ((producerLeAt_iff_probe _ _ _).mp b e o tmp)
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o seen
  cases o with
  | trivial => exact CommonFinite.probeAt_trivial _ _
  | impossible => exact False.elim (
      ((CommonFinite.probeAt_inter _ _ _ _).mp (use e .impossible seen)).elim (oldA.not_impossible e) (oldB.not_impossible e))
  | role k =>
    apply (CommonFinite.probeAt_inter _ _ _ _).mpr
    exact ((CommonFinite.probeAt_inter _ _ _ _).mp (use e (.role k) seen)).elim
      (fun a => Or.inl ((newA.role _ _).mpr ((oldA.role _ _).mp a)))
      (fun b => Or.inr ((newB.role _ _).mpr ((oldB.role _ _).mp b)))
  | _ => all_goals exact rebuildTest e _ _ rfl seen

theorem union_same_heads (A B A' B' : T) (h j : Head) (r : Nat) (diff : h ≠ j)
    (oldA : Root A h r) (oldB : Root B j r) (newA : Root A' h r) (newB : Root B' j r)
    (e : E) (o : O) : ProbeAt rowLe r e (.union A B) o ↔ ProbeAt rowLe r e (.union A' B') o := by
  have disjoint {X Y : T} (x : Root X h r) (y : Root Y j r) (p : O) (k : Head)
      (found : testHead p = some k) : ¬ ProbeAt rowLe r e (.union X Y) p := by
    intro probe
    obtain ⟨u,v⟩ := (CommonFinite.probeAt_union _ _ _ _).mp probe
    exact diff ((x.structural e p k found u).symm.trans (y.structural e p k found v))
  cases o with
  | trivial => exact ⟨fun _ => CommonFinite.probeAt_trivial _ _,fun _ => CommonFinite.probeAt_trivial _ _⟩
  | impossible =>
    exact ⟨fun h => False.elim (oldA.not_impossible e ((CommonFinite.probeAt_union _ _ _ _).mp h).1),
      fun h => False.elim (newA.not_impossible e ((CommonFinite.probeAt_union _ _ _ _).mp h).1)⟩
  | role k =>
    exact (CommonFinite.probeAt_union _ _ _ _).trans
      ((and_congr ((oldA.role e k).trans (newA.role e k).symm)
        ((oldB.role e k).trans (newB.role e k).symm)).trans
      (CommonFinite.probeAt_union _ _ _ _).symm)
  | _ =>
    all_goals exact ⟨fun q => False.elim (disjoint oldA oldB _ _ rfl q),
      fun q => False.elim (disjoint newA newB _ _ rfl q)⟩

structure Heads {ι : Type} {positive : Bool} (a : Cert ι positive) (h : Head) where
  val : ∀ e d r, Root (Common.observeTy d (a.value e)) h r
  bound : ∀ d r, Root (Common.observeTy d a.bound) h r

theorem arrow_heads {ι : Type} {p : Bool} (a : Cert ι (!p)) (b : Cert ι p) (ri ro : Row) :
    Heads (PolarEnvelope.fn a b ri ro) .arrow := by
  constructor
  · intro e d r; cases d <;> exact realArrow _ _ _ _ _
  · intro d r; cases d <;> exact realArrow _ _ _ _ _

theorem variant_heads {ι : Type} {p : Bool} (a : Cert ι p) (l : Nat) :
    Heads (PolarEnvelope.variant l a) (.variant l) := by
  constructor
  · intro e d r; cases d <;> exact realVariant _ _ _
  · intro d r; cases d <;> exact realVariant _ _ _

def meetUpper {ι : Type} {h j : Head} (a b : Cert ι true) (u : Heads a h) (v : Heads b j)
    (diff : h ≠ j) : Cert ι true where
  value e := .inter (a.value e) (b.value e)
  bound := .inter a.bound b.bound
  ordered e := Common.common_inter_mono (a.ordered e) (b.ordered e)
  transfer d r Q tag abs original := by
    let e : ι → Ty := fun _ => tagged tag
    have left := take_left Q _ _ h j r diff (u.val e d r) (v.val e d r) original
    have right := take_right Q _ _ h j r diff (u.val e d r) (v.val e d r) original
    have xa := a.transfer d r (project (keep h) Q) tag (fun z => abs (HeadProjection.tags_subset _ _ z)) left
    have xb := b.transfer d r (project (keep j) Q) tag (fun z => abs (HeadProjection.tags_subset _ _ z)) right
    exact rebuild Q _ _ _ _ h j r (u.val e d r) (v.val e d r) (u.bound d r) (v.bound d r) original xa xb

def unionLower {ι : Type} {h j : Head} (a b : Cert ι false) (u : Heads a h) (v : Heads b j)
    (diff : h ≠ j) : Cert ι false where
  value e := .union (a.value e) (b.value e)
  bound := .union a.bound b.bound
  ordered e := Common.common_union_mono (a.ordered e) (b.ordered e)
  transfer d r Q tag _ original := by
    let e : ι → Ty := fun _ => tagged tag
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro c o test
    have same := union_same_heads _ _ _ _ h j r diff (u.val e d r) (v.val e d r) (u.bound d r) (v.bound d r) c o
    exact (producerLeAt_iff_probe _ _ _).mp original c o (same.mpr test)

end Yulang.I143.C688.HeadedLattice
