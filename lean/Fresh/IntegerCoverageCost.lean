import Fresh.UnionIntegerCase

/-! Count one call per comparison in the reference merge sort. The proof
    is independent of the comparator and includes repeated endpoints. -/
namespace Fresh.MergeWork
variable {α : Type} (le : α → α → Bool)

def merge (as bs : List α) : List α × Nat :=
  match as, bs with
  | [], ys => (ys,0)
  | xs, [] => (xs,0)
  | x::xs, y::ys =>
    if le x y then
      let (zs,c) := merge xs (y::ys)
      (x::zs,c+1)
    else
      let (zs,c) := merge (x::xs) ys
      (y::zs,c+1)

theorem merged (xs ys : List α) :
    (merge le xs ys).1 = List.merge xs ys le ∧
    (merge le xs ys).2 ≤ xs.length + ys.length := by
  fun_induction merge le xs ys
  · simp
  · simp
  all_goals
    rename_i h zs c e ih
    simp only [e,List.length_cons] at ih
    simp [h,ih.1]
    omega

/-- The depth parameter controls recursive splitting only. The main
    theorem uses enough levels for every sublist to reach length one. -/
def sort : Nat → List α → List α × Nat
  | 0, xs => (xs,0)
  | _+1, [] => ([],0)
  | _+1, [a] => ([a],0)
  | k+1, a::b::xs =>
    let parts := (a::b::xs).splitAt ((xs.length+3)/2)
    let (left,l) := sort k parts.1
    let (right,r) := sort k parts.2
    let (result,n) := merge le left right
    (result,l+r+n)

theorem sorted (k : Nat) (xs : List α) (h : xs.length ≤ 2^k) :
    (sort le k xs).1 = xs.mergeSort le ∧ (sort le k xs).2 ≤ xs.length * k := by
  induction k generalizing xs with
  | zero =>
    match xs with
    | [] | [_] => simp [sort]
    | _::_::_ => simp at h
  | succ k ih =>
    match xs with
    | [] | [_] => simp [sort]
    | a::b::xs =>
      let v := a::b::xs
      let i := (xs.length+3)/2
      have len : v.length = xs.length+2 := rfl
      have half : v.length ≤ 2^k * 2 := by rwa [← Nat.pow_succ]
      have l := ih (v.take i) (by rw [List.length_take]; unfold i; omega)
      have r := ih (v.drop i) (by rw [List.length_drop]; unfold i; omega)
      have m := merged le (sort le k (v.take i)).1 (sort le k (v.drop i)).1
      constructor
      · simp only [sort,List.mergeSort,List.MergeSort.Internal.splitInTwo,List.splitAt_eq]
        exact m.1.trans (by rw [l.1,r.1]; rfl)
      · simp only [sort,List.splitAt_eq]
        have bound := m.2
        rw [show (sort le k (v.take i)).1.length = (v.take i).length by
              rw [l.1,List.length_mergeSort],
            show (sort le k (v.drop i)).1.length = (v.drop i).length by
              rw [r.1,List.length_mergeSort]] at bound
        have total : (v.take i).length + (v.drop i).length = v.length := by
          rw [List.length_take,List.length_drop]
          omega
        have step := Nat.add_le_add (Nat.add_le_add l.2 r.2) bound
        rw [← Nat.add_mul,total,← Nat.mul_succ] at step
        exact step

def measure (xs : List α) := sort le (xs.length.log2 + 1) xs

theorem comparisons (xs : List α) :
    (measure le xs).1 = xs.mergeSort le ∧
    (measure le xs).2 ≤ xs.length * (xs.length.log2 + 1) :=
  sorted le _ xs (Nat.le_of_lt Nat.lt_log2_self)

end Fresh.MergeWork

namespace Fresh.IntegerCoverage

/-- The units are input rows filtered, spans collected, endpoint comparisons
    during sorting, and visits in the sweep. No unit prices are assigned to
    unbounded integer arithmetic or copying list cells. -/
def measured (rows : List Row) : Bool × Nat :=
  let ranges := (select rows).map Row.span
  let (ordered,cmp) := MergeWork.measure order ranges
  let (ok,scan) := sweep none ordered
  (ok,rows.length + ranges.length + cmp + scan)

private theorem log_mono {m n : Nat} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases pos : m = 0
  · subst m; exact Nat.zero_le _
  · exact (Nat.le_log2 (by omega : n ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le pos) h)

theorem cost (rows) :
    (measured rows).1 = (check rows).1 ∧
    (measured rows).2 ≤ rows.length * (rows.length.log2 + 4) := by
  let rs := (select rows).map Row.span
  have len : rs.length ≤ rows.length := by
    rw [List.length_map]
    exact List.length_filter_le ..
  obtain ⟨same,cmp⟩ := MergeWork.comparisons order rs
  have c := Nat.le_trans cmp (Nat.mul_le_mul len (Nat.add_le_add_right (log_mono len) 1))
  have v := visits (MergeWork.measure order rs).1 none
  have s : (sweep none (MergeWork.measure order rs).1).2 ≤ rows.length := by
    rw [same,List.length_mergeSort] at v
    rw [same]
    exact Nat.le_trans v len
  constructor
  · change (sweep none (MergeWork.measure order rs).1).1 = _
    rw [same]
    rfl
  · change rows.length + rs.length + (MergeWork.measure order rs).2 +
        (sweep none (MergeWork.measure order rs).1).2 ≤ _
    rw [Nat.mul_add]
    rw [Nat.mul_add] at c
    omega

end Fresh.IntegerCoverage

namespace Fresh.Interval.UnionFlow.Again.Integer.Program
variable (p : Program)

/-- Charge one visit per declaration plus the row projection and the
    measured coverage check. Stop on the first uncovered declaration. -/
def inspectRows : List Nat → Bool × Nat
  | [] => (true,0)
  | i::rest =>
    let as := (p.code i).arms
    let (ok,units) := IntegerCoverage.measured (as.map Arm.row)
    if ok then
      let (pass,more) := inspectRows rest
      (pass,1 + as.length + units + more)
    else (false,1 + as.length + units)

def inputSize (is : List Nat) := (is.map (fun i => (p.code i).arms.length + 1)).sum

theorem inspection (is : List Nat) :
    (p.inspectRows is).1 = is.all (fun i => exhaustive (p.code i).arms) ∧
    (p.inspectRows is).2 ≤ p.inputSize is * ((p.inputSize is).log2 + 5) := by
  induction is with
  | nil => simp [inspectRows,inputSize]
  | cons i is ih =>
    let arms := (p.code i).arms
    let total := p.inputSize (i :: is)
    have len : total = arms.length + 1 + p.inputSize is := by simp [total,inputSize,arms]
    obtain ⟨eq,c⟩ := IntegerCoverage.cost (arms.map Arm.row)
    rw [List.length_map] at c
    have lc := IntegerCoverage.log_mono (by omega : arms.length ≤ total)
    have rc := IntegerCoverage.log_mono (by omega : p.inputSize is ≤ total)
    have small := Nat.le_trans c (Nat.mul_le_mul_left _ (Nat.add_le_add_right lc 4))
    have rest := Nat.le_trans ih.2 (Nat.mul_le_mul_left _ (Nat.add_le_add_right rc 5))
    have account : 1 + arms.length + (IntegerCoverage.measured (arms.map Arm.row)).2 +
        (p.inspectRows is).2 ≤ total * (total.log2 + 5) := by
      conv => rhs; lhs; rw [len]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add arms.length]
      rw [Nat.mul_add] at small
      omega
    have equiv : exhaustive (p.code i).arms =
        (IntegerCoverage.measured ((p.code i).arms.map Arm.row)).1 := eq.symm
    simp only [inspectRows,List.all_cons,equiv]
    split
    next ok => simp only [ok,Bool.true_and,ih.1,true_and]; exact account
    next bad =>
      have off := Bool.eq_false_iff.mpr bad
      simp only [off,Bool.false_and,true_and]
      exact Nat.le_trans (Nat.le_add_right ..) account

theorem checked :
    ((p.inspectRows p.names).1 = true ↔ p.Total) ∧
    (p.inspectRows p.names).2 ≤ p.inputSize p.names * ((p.inputSize p.names).log2 + 5) :=
  ⟨by rw [(p.inspection p.names).1]; exact p.valid_iff,(p.inspection p.names).2⟩

/-- Instrument only the coverage gate. The downstream inference and
    code generation report (including its own counters) stays identical. -/
def counted :=
  let (ok,cost) := p.inspectRows p.names
  (if ok then some p.source.compile else none,cost)

theorem compile_cost :
    p.counted.1 = p.compile ∧
    p.counted.2 ≤ p.inputSize p.names * ((p.inputSize p.names).log2 + 5) := by
  constructor
  · simp only [counted,compile,valid,(p.inspection p.names).1]
    rfl
  · exact p.checked.2

end Fresh.Interval.UnionFlow.Again.Integer.Program
