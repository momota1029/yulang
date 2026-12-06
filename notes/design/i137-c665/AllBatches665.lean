import FrameScan665
import GroupCompare665
open I137Observer662

namespace Dots.I137.C665.ErrorRun

def collapsedBatch (frameOwner : Option Nat) (xs : Batch) : Option Recovery := do
  let (_, first) ← xs.head?
  let (_, last) ← xs.getLast?
  return asRecord frameOwner ⟨first.lo, last.hi⟩

def groupedRecords (frameOwner : Option Nat) (batches : List Batch) : List Recovery :=
  batches.filterMap (collapsedBatch frameOwner)

def rawBatchRecords (frameOwner : Option Nat) (xs : Batch) : List Recovery :=
  xs.map (fun e => asRecord frameOwner e.2)

theorem collapsed_of_indexed {first lo last hi : Nat} {xs : Batch}
    (h : IndexedRun first lo last hi xs) (owner : Option Nat) :
    collapsedBatch owner xs = some (asRecord owner ⟨lo,hi⟩) := by
  obtain ⟨l,hl,hlo⟩ := indexed_run_first h
  obtain ⟨r,hr,hhi⟩ := indexed_run_right h
  simp [collapsedBatch,hl,hr,hlo,hhi]

theorem rawBatchRecords_map (frame : Option Nat) (xs : Batch) :
    rawBatchRecords frame xs = (xs.map Prod.snd).map (asRecord frame) := by
  simp [rawBatchRecords,List.map_map,Function.comp_def]

theorem grouped_all_fits_exactly (frame : Option Nat) (batches : List Batch)
    (good : GoodBatches batches) :
    (groupedRecords frame batches).length = batches.length := by
  induction batches with
  | nil => rfl
  | cons batch tail ih =>
    have ht : GoodBatches tail := fun x hx => good x (.tail _ hx)
    obtain ⟨i,l,j,r,h⟩ := good batch (.head _)
    have step : groupedRecords frame (batch::tail) =
        asRecord frame ⟨l,r⟩ :: groupedRecords frame tail := by
      simp [groupedRecords, collapsed_of_indexed h frame]
    rw [step]
    simp only [List.length_cons, ih ht]

theorem grouped_pass_iff_flatten
    (target : Range) (ht : target.lo < target.hi) (owner : Nat) (frame : Option Nat)
    (head tail : List Recovery) (batches : List Batch) (good : GoodBatches batches) :
    recoverySafe (some (head ++ groupedRecords frame batches ++ tail)) (span target) owner =
    recoverySafe (some (head ++ rawBatchRecords frame batches.flatten ++ tail)) (span target) owner := by
  induction batches generalizing head with
  | nil => rfl
  | cons batch more ih =>
    have hgood : GoodBatches more := fun x hx => good x (.tail _ hx)
    obtain ⟨iu,lu,iv,rv,g⟩ := good batch (.head _)
    have eq := collapsed_of_indexed g frame
    have hrun : Run lu rv (batch.map Prod.snd) := indexed_run_forgets_index g
    simp only [groupedRecords,List.filterMap_cons,eq,List.flatten_cons,rawBatchRecords,List.map_append] at *
    have core := fuse_consecutive_safe hrun head
      (List.filterMap (collapsedBatch frame) more ++ tail) target ht owner frame
    have core' :
        recoverySafe (some (head ++ asRecord frame ⟨lu,rv⟩ ::
          List.filterMap (collapsedBatch frame) more ++ tail)) (span target) owner =
        recoverySafe (some (head ++ batch.map (fun e => asRecord frame e.2) ++
          (List.filterMap (collapsedBatch frame) more ++ tail))) (span target) owner := by
      simpa [List.append_assoc,List.map_map,Function.comp_def] using core
    rw [core']
    simpa only [List.append_assoc] using
      ih (head ++ batch.map (fun e => asRecord frame e.2)) hgood

theorem frame_scan_observation
    (start : Nat) (kids : List Item) (ordered : GoodInput kids)
    (target : Range) (ht : target.lo < target.hi) (owner : Nat) (frame : Option Nat)
    (head tail : List Recovery) :
    recoverySafe (some (head ++ groupedRecords frame (collect start [] kids) ++ tail))
      (span target) owner =
    recoverySafe (some (head ++ rawBatchRecords frame (rawErrors start kids) ++ tail))
      (span target) owner := by
  have g := grouped_pass_iff_flatten target ht owner frame head tail
    (collect start [] kids) (scan_batches_are_runs start kids ordered)
  simpa [collect_raw_exact] using g

theorem batch_count_le_fragments (bs : List Batch) (good : GoodBatches bs) :
    bs.length ≤ bs.flatten.length := by
  induction bs with
  | nil => decide
  | cons hd tail ih =>
    have tailGood : GoodBatches tail := fun b hb => good b (.tail _ hb)
    have m := ih tailGood
    obtain ⟨i,l,j,r,h⟩ := good hd (.head _)
    obtain ⟨p,hp,hl⟩ := indexed_run_first h
    have hn : hd ≠ [] := by
      intro empty
      simp [empty] at hp
    have pos : 0 < hd.length := List.length_pos_iff.mpr hn
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

def budgeted (cap current : Nat) (rs : List Recovery) : Option (List Recovery) :=
  (Dots.I137.C665.RecoveryOrdinal.reserveMany cap current rs.length).map (fun _ => rs)

theorem budgeted_exact (cap current : Nat) (rs : List Recovery) (hc : current ≤ cap) :
    budgeted cap current rs = if current+rs.length ≤ cap then some rs else none := by
  unfold budgeted
  rw [Dots.I137.C665.RecoveryOrdinal.exact_reservation _ _ _ hc]
  split <;> rfl

/-- If the more expensive ungrouped record stream fits, both projections are
available. Then positivity and same-owner grouping suffice for exact
equivalence of the observer's Boolean answer. No converse budget guarantee. -/
theorem budgeted_grouping
    (cap current : Nat) (hc : current ≤ cap)
    (target : Range) (ht : target.lo < target.hi) (owner : Nat) (frame : Option Nat)
    (head tail : List Recovery) (bs : List Batch) (good : GoodBatches bs)
    (fits : current + (head ++ rawBatchRecords frame bs.flatten ++ tail).length ≤ cap) :
    recoverySafe (budgeted cap current (head ++ groupedRecords frame bs ++ tail))
       (span target) owner =
    recoverySafe (budgeted cap current (head ++ rawBatchRecords frame bs.flatten ++ tail))
       (span target) owner := by
  have ordered := batch_count_le_fragments bs good
  have count := grouped_all_fits_exactly frame bs good
  have enough : current + (head ++ groupedRecords frame bs ++ tail).length ≤ cap := by
    simp only [List.length_append, count, rawBatchRecords, List.length_map] at fits ⊢
    omega
  rw [budgeted_exact _ _ _ hc, budgeted_exact _ _ _ hc, ite_eq_left_of_eq_true _ _ (eq_true enough),
    ite_eq_left_of_eq_true _ _ (eq_true fits)]
  exact grouped_pass_iff_flatten target ht owner frame head tail bs good

#print axioms collapsed_of_indexed
#print axioms rawBatchRecords_map
#print axioms grouped_all_fits_exactly
#print axioms grouped_pass_iff_flatten
#print axioms frame_scan_observation
#print axioms batch_count_le_fragments
#print axioms budgeted_exact
#print axioms budgeted_grouping

end Dots.I137.C665.ErrorRun
