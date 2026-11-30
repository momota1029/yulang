import Yulang.GeneralDeclarativeI65I74G13CenterData527

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527

variable {Arg : Type}

def firstOriginalIndex527 (bs : List Nat) (n : Nat) : Option Nat :=
  bs.findIdx? (· == n)

theorem first_index_reads_an_actual_source_name_and_checks_every_earlier_position527
    (bs : List Nat) (n i : Nat) :
    firstOriginalIndex527 bs n = some i ↔
      bs[i]? = some n ∧ ∀ j < i, bs[j]? ≠ some n := by
  unfold firstOriginalIndex527
  rw [List.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨bound,same,earlier⟩
    refine ⟨?_,?_⟩
    · simpa [List.getElem?_eq_getElem bound] using same
    · intro j lt got
      have jlt := Nat.lt_trans lt bound
      apply earlier j lt
      simpa [List.getElem?_eq_getElem jlt] using got
  · rintro ⟨look,earlier⟩
    obtain ⟨bound,atRead⟩ := List.getElem?_eq_some_iff.mp look
    refine ⟨bound,?_,?_⟩
    · simpa using atRead
    · intro j lt same
      apply earlier j lt
      have jlt := Nat.lt_trans lt bound
      simpa [List.getElem?_eq_getElem jlt] using same

def readCenterReceiptAt527 (center : Arg → Nat) (bs : List Nat) (args : List Arg) (j : Nat) : Option CenterReceipt527 := do
  let n ← bs[j]?
  let i ← firstOriginalIndex527 bs n
  let a ← args[i]?
  let b ← args[j]?
  if i < j ∧ center a ≠ center b then some ⟨n,i,j,center a,center b⟩ else none

theorem read_center_receipt_is_exactly_the_original_later_position527
    (center : Arg → Nat) (bs : List Nat) (args : List Arg) (j : Nat) (r : CenterReceipt527) :
    readCenterReceiptAt527 center bs args j = some r ↔
      r.later = j ∧ FromExactOriginalPosition527 center bs args r := by
  unfold readCenterReceiptAt527
  constructor
  · intro decoded
    obtain ⟨n,atJ,step⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨i,atI,step⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨a,firstArg,step⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨b,laterArg,step⟩ := Option.bind_eq_some_iff.mp step
    by_cases good : i < j ∧ center a ≠ center b
    · simp only [ite_eq_left good,Option.some.injEq] at step
      subst r
      obtain ⟨first,prev⟩ := (first_index_reads_an_actual_source_name_and_checks_every_earlier_position527 ..).mp atI
      exact ⟨rfl,good.1,first,atJ,prev,a,b,firstArg,laterArg,rfl,rfl,good.2⟩
    · simp [good] at step
  · rintro ⟨rfl,less,first,later,earlier,a,b,atI,atJ,ca,cb,diff⟩
    have got := (first_index_reads_an_actual_source_name_and_checks_every_earlier_position527 ..).mpr ⟨first,earlier⟩
    cases r
    simp_all

def produceCenterTape527 (center : Arg → Nat) (bs : List Nat) (args : List Arg) : List CenterReceipt527 :=
  (List.range bs.length).filterMap (readCenterReceiptAt527 center bs args)

theorem produce_center_tape_has_every_original_repetition_in_source_order527
    (center : Arg → Nat) (bs : List Nat) (args : List Arg) :
    ExactCenterTape527 center bs args (produceCenterTape527 center bs args) := by
  unfold ExactCenterTape527 produceCenterTape527
  constructor
  · apply List.Pairwise.filterMap _ _ List.pairwise_lt_range
    intro a b inOrder u h v k
    rw [(read_center_receipt_is_exactly_the_original_later_position527 ..).mp h |>.1,
      (read_center_receipt_is_exactly_the_original_later_position527 ..).mp k |>.1]
    exact inOrder
  · intro r
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨j,_,h⟩
      exact (read_center_receipt_is_exactly_the_original_later_position527 ..).mp h |>.2
    · intro exactness
      obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp exactness.2.2.1
      exact ⟨r.later,List.mem_range.mpr bound,
        (read_center_receipt_is_exactly_the_original_later_position527 ..).mpr ⟨rfl,exactness⟩⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527
