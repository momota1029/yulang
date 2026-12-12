import Fresh.IntervalMemoCover

/-!
Both propagation schedules compute the least stable closed edge set.
The problem lists can differ in order and multiplicity.
-/
namespace Fresh.Interval.Rigid.Memo
open Refine

variable {v : Labels} {cs ds : Constraints} {ns : List I} {ρ : Assignment} {r : Result}

theorem reference_kept (v ns cs) : cs ⊆ (Rigid.run v ns cs).problem := by
  rw [Rigid.run]
  split
  · exact List.Subset.refl _
  · exact List.Subset.trans (List.subset_append_right _ _) (reference_kept _ _ _)
termination_by (remaining ns cs).length
decreasing_by exact decreases (by assumption)

theorem memo_kept {cs} (ok : (run v ns cs).result = some r) : cs ⊆ r.problem := by
  rw [run] at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · cases ok; exact List.Subset.refl _
  · exact List.Subset.trans (List.subset_append_right _ _) (memo_kept ok)
termination_by (remaining ns cs).length
decreasing_by exact decreases (by assumption)

theorem reference_least {cs} (ns) (sat : Sat v cs ρ)
    (done : Final v ds) (sub : cs ⊆ saturate ds) :
    (Rigid.run v ns cs).problem ⊆ saturate ds := by
  rw [Rigid.run]
  split
  · exact sub
  · let es := (Rigid.scan v (graph cs)).pending
    let more := fresh ns (graph cs) es
    have src : more ⊆ es := fun _ m => (List.mem_filter.mp m).1
    have valid := pending_ok (g := graph cs) (closure sat) (saturated cs)
    have next : Sat v (more ++ cs) ρ := by
      intro a b m
      rcases List.mem_append.mp m with new | old
      · exact (valid _ (src new)).2.2
      · exact sat _ _ old
    exact reference_least ns next done
      (List.append_subset.mpr ⟨List.Subset.trans src (done.contains sub sat),sub⟩)
termination_by (remaining ns cs).length
decreasing_by exact decreases (by assumption)

theorem memo_least {cs} (sat : Sat v cs ρ) (done : Final v ds)
    (sub : cs ⊆ saturate ds) (ok : (run v ns cs).result = some r) :
    r.problem ⊆ saturate ds := by
  rw [run] at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · cases ok; exact sub
  · apply memo_least ((round_exact _ ns _ _).mpr sat) done _ ok
    refine List.append_subset.mpr ⟨?_,sub⟩
    intro e m
    exact done.contains sub sat ((pending (g := graph cs) (closure sat) _).mp
      (List.mem_eraseDups.mp (List.mem_filter.mp m).1))
termination_by (remaining ns cs).length
decreasing_by exact decreases (by assumption)

theorem agreement (ok : checked v cs = some r) :
    Extends (graph r.problem) (graph (result v cs).problem) ∧
    Extends (graph (result v cs).problem) (graph r.problem) := by
  have good := sound_checked ok
  have sat := good.witness
  have refDone : Final v (result v cs).problem :=
    ⟨⟨_,(result_exact _ _ _).mpr sat⟩,(result_ok sat).1⟩
  have memoDone : Final v r.problem :=
    ⟨⟨_,(good.same _).mpr sat⟩,good.fixedPoint⟩
  unfold checked at ok
  obtain ⟨_,runEq,test⟩ := Option.bind_eq_some_iff.mp ok
  split at test
  · cases test
    exact ⟨covers (memo_least sat refDone
        (List.Subset.trans (reference_kept _ _ _) (kept _)) runEq),
      covers (reference_least _ sat memoDone
        (List.Subset.trans (memo_kept runEq) (kept _)))⟩
  · contradiction

end Fresh.Interval.Rigid.Memo
