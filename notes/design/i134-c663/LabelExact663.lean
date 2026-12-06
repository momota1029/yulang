import AllocationLaw663

open Yulang
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570 (labelKey)
open C660

namespace LabelExact663

private def bytesKey (xs : List UInt8) : Nat :=
  xs.foldl (fun n b => 257 * n + b.toNat + 1) 0

private theorem snoc_key (ys : List UInt8) (b : UInt8) :
    bytesKey (ys ++ [b]) = 257 * bytesKey ys + (b.toNat + 1) := by
  simp only [bytesKey,List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.add_assoc]

/-- Base 257 with digits 1 through 256. The last byte is recoverable
mod 257, and an empty label is the only zero encoding. This is not a
hash collision assumption. -/
theorem exact_byte_list_keys (xs ys : List UInt8)
    (h : bytesKey xs = bytesKey ys) : xs = ys := by
  suffices H : ∀ a b : List UInt8, bytesKey a.reverse = bytesKey b.reverse → a = b by
    have hr : bytesKey xs.reverse.reverse = bytesKey ys.reverse.reverse := by simpa using h
    simpa using congrArg List.reverse (H xs.reverse ys.reverse hr)
  intro a b eq
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons c cs =>
      rw [List.reverse_cons,snoc_key] at eq
      change 0 = _ at eq
      omega
  | cons c cs ih =>
    cases b with
    | nil =>
      rw [List.reverse_cons,snoc_key] at eq
      change _ = 0 at eq
      omega
    | cons d ds =>
      simp only [List.reverse_cons,snoc_key] at eq
      have n : c.toNat < 256 := c.toNat_lt
      have m : d.toNat < 256 := d.toNat_lt
      have last := congrArg (· % 257) eq
      simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (show c.toNat+1<257 by omega),
        Nat.mod_eq_of_lt (show d.toNat+1<257 by omega)] at last
      have cd : c = d := UInt8.toNat.inj (by omega)
      have prev : bytesKey cs.reverse = bytesKey ds.reverse := by omega
      rw [cd,ih _ prev]

theorem exact_source_label_key (x y : String) : labelKey x = labelKey y ↔ x = y := by
  constructor
  · intro h
    apply String.toByteArray_inj.mp
    have ht : bytesKey x.toByteArray.data.toList = bytesKey y.toByteArray.data.toList := by
      simpa [bytesKey,Array.foldl_toList,String.toUTF8_eq_toByteArray,labelKey] using h
    have arrays := Array.toList_inj.mp (exact_byte_list_keys _ _ ht)
    cases u : x.toByteArray
    cases v : y.toByteArray
    simp only [u,v] at arrays
    exact congrArg ByteArray.mk arrays
  · intro hx
    subst y
    rfl

/-- No caller assumption about distinct numeric keys is needed for
different exact original labels in this same bounded record fragment. -/
theorem distinct_authored_labels_not_same_regular_type (g : I121.FreshGraph)
    (x y : String) (h : x ≠ y) :
    ¬ RegularInferenceModel.Equivalent (Row := Unit) (fun _ _ => True)
      (regularRecord x g) (regularRecord y g) :=
  regular_record_label_not_equivalent660 g (fun k => h ((exact_source_label_key _ _).mp k))

theorem multibyte_labels_cannot_be_prefix_or_normalization_aliases :
    labelKey "葉" ≠ labelKey "葉a" ∧ labelKey "é" ≠ labelKey "é" := by decide +kernel

/-- This is equality of the selected regular values, not full unfolding
equivalence across arbitrary record recursive graphs. The two exact
label coordinates are precisely what this narrow representation retains. -/
theorem regular_view_equality_exact (g h : I121.FreshGraph) (x y : String) :
    regularRecord x g = regularRecord y h ↔ x = y ∧ g.field = h.field := by
  constructor
  · intro eq
    have out := RegularValueTypes.Layer.record.inj eq
    have block := (RegularInferenceModel.State.block.inj out.2.1).1
    have inner := List.cons.inj block
    exact ⟨(exact_source_label_key x y).mp out.1,
      (RegularValueTypes.Layer.record.inj inner.1).1⟩
  · rintro ⟨rfl,fields⟩
    simp [regularRecord,itemState,fields]

theorem authored_regular_view_eq_exact (files files' : List OriginalFile)
    (q q' : OriginalOccurrence) (p p' : PreludePacket)
    (h : PreludeOriginWritten files q p) (h' : PreludeOriginWritten files' q' p')
    (x y : String) :
    regularRecord x p.graph = regularRecord y p'.graph ↔
      x = y ∧ p.source.recursion.field = p'.source.recursion.field := by
  rw [regular_view_equality_exact,(AuthoredPair663.authored_graph_index663 h).2,
    (AuthoredPair663.authored_graph_index663 h').2,exact_source_label_key]

end LabelExact663

#print axioms LabelExact663.exact_byte_list_keys
#print axioms LabelExact663.exact_source_label_key
#print axioms LabelExact663.distinct_authored_labels_not_same_regular_type
#print axioms LabelExact663.multibyte_labels_cannot_be_prefix_or_normalization_aliases

#print axioms LabelExact663.regular_view_equality_exact
#print axioms LabelExact663.authored_regular_view_eq_exact
