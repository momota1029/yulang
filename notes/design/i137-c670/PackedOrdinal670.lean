import BindingWhitespace670

namespace Dots.I137.C670
open Dots.I137.C668
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133 (lexicalPack)

theorem frozen_pack_accepts_at_most_one_ordinal_for_a_given_entry
    (files : List OriginalPayload) (q r : OccurrenceQuery)
    (samePath : q.file = r.file) (p1 p2 : PackedEntry)
    (a : frozenPack files q = some p1) (b : frozenPack files r = some p2) :
    q.ordinal = r.ordinal := by
  unfold frozenPack lexicalPack at a b
  obtain ⟨e1,rd1,pa⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨e2,rd2,pb⟩ := Option.bind_eq_some_iff.mp b
  change readEntry (files.map asOriginal) q.file = some e1 at rd1
  change readEntry (files.map asOriginal) r.file = some e2 at rd2
  rw [samePath] at rd1
  have sameEntry := Option.some.inj (rd1.symm.trans rd2)
  subst e2
  unfold packEntry at pa pb
  obtain ⟨s1,rows1,finish1⟩ := Option.bind_eq_some_iff.mp pa
  obtain ⟨s2,rows2,finish2⟩ := Option.bind_eq_some_iff.mp pb
  have sameRows := Option.some.inj (rows1.symm.trans rows2)
  subst s2
  split at finish1
  · rename_i good1
    split at finish2
    · rename_i good2
      have u1 := (Bool.and_eq_true_iff.mp good1).1
      have u2 := (Bool.and_eq_true_iff.mp u1).1
      have u3 := (Bool.and_eq_true_iff.mp u2).1
      have u4 := (Bool.and_eq_true_iff.mp u3).1
      have u5 := (Bool.and_eq_true_iff.mp u4).1
      have u6 := (Bool.and_eq_true_iff.mp u5).1
      have u7 := (Bool.and_eq_true_iff.mp u6).1
      have w1 := (Bool.and_eq_true_iff.mp u7).2
      have v1 := (Bool.and_eq_true_iff.mp good2).1
      have v2 := (Bool.and_eq_true_iff.mp v1).1
      have v3 := (Bool.and_eq_true_iff.mp v2).1
      have v4 := (Bool.and_eq_true_iff.mp v3).1
      have v5 := (Bool.and_eq_true_iff.mp v4).1
      have v6 := (Bool.and_eq_true_iff.mp v5).1
      have v7 := (Bool.and_eq_true_iff.mp v6).1
      have w2 := (Bool.and_eq_true_iff.mp v7).2
      exact (beq_iff_eq.mp w1).trans (beq_iff_eq.mp w2).symm
    · contradiction
  · contradiction

#print axioms frozen_pack_accepts_at_most_one_ordinal_for_a_given_entry
end Dots.I137.C670
