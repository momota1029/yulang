import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ByteScan622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

private theorem stripListPrefix_append623 (p t : List Char) :
    stripListPrefix p (p ++ t) = some t := by simp [stripListPrefix]

theorem unframe_append623 (pre s post : String) :
    unframe (pre ++ s ++ post) pre post = some s := by
  simp [unframe,String.toList_append,List.append_assoc,stripListPrefix_append623,
    List.reverse_append]

private theorem divide_ne_nil623 (fuel : Nat) (p xs rev : List Char) :
    divide fuel p xs rev ≠ [] := by
  induction fuel generalizing xs rev with
  | zero => simp [divide]
  | succ n ih =>
    cases xs with
    | nil => simp [divide]
    | cons x xs =>
      rw [divide]
      split
      · simp
      · exact ih _ _

/-- Joining all of the divided pieces preserves the input, with the
pending reversed prefix restored, even if the scan has short fuel. -/
private theorem divide_join623 (fuel : Nat) (p : List Char) (xs rev : List Char) :
    List.intercalate p (divide fuel p xs rev) = rev.reverse ++ xs := by
  induction fuel generalizing xs rev with
  | zero => simp [divide]
  | succ n ih =>
    cases xs with
    | nil => simp [divide]
    | cons x xs =>
      rw [divide]
      split
      · rename_i hs
        have nonEmpty : divide n p ((x::xs).drop p.length) [] ≠ [] := divide_ne_nil623 n p ((x::xs).drop p.length) []
        have splice : p ++ (x :: xs).drop p.length = x :: xs := by
          have hh := beq_iff_eq.mp hs
          calc
            p ++ (x::xs).drop p.length = (x::xs).take p.length ++ (x::xs).drop p.length :=
              congrArg (· ++ (x::xs).drop p.length) hh.symm
            _ = x::xs := List.take_append_drop _ _
        cases eq : divide n p ((x::xs).drop p.length) [] with
        | nil => contradiction
        | cons a rest =>
          have h := ih ((x::xs).drop p.length) []
          simp only [eq,List.reverse_nil,List.nil_append] at h
          rw [List.intercalate_cons_cons,h,List.append_assoc,splice]
      · rw [ih]
        simp [List.reverse_cons,List.append_assoc]

private theorem join_split_all623 (s sep : String) :
    String.intercalate sep (splitAll s sep) = s := by
  apply String.toList_injective
  simp only [String.toList_intercalate,splitAll,List.map_map,Function.comp_def,String.toList_ofList]
  simpa using divide_join623 s.toList.length sep.toList s.toList []

private theorem divide_token_stop623 (n : Nat) (c : Char) (p xs rev : List Char)
    (h : c ∉ xs) :
    divide (xs.length + n) (c::p) xs rev = [rev.reverse ++ xs] := by
  induction xs generalizing rev with
  | nil => cases n <;> simp [divide]
  | cons x xs ih =>
    have hx : x ≠ c := fun e => h (by simp [e])
    have ht : c ∉ xs := fun hm => h (List.mem_cons_of_mem _ hm)
    have hlen : (x::xs).length + n = xs.length+n+1 := by simp; omega
    rw [hlen,divide]
    have noSep : ((x::xs).take (c::p).length == c::p) = false := by simp [hx]
    rw [noSep]
    simp only [Bool.false_eq_true,ite_false]
    rw [ih (x::rev) ht]
    simp [List.reverse_cons,List.append_assoc]

private theorem divide_token_cut623 (n : Nat) (c : Char) (p xs ys rev : List Char)
    (h : c ∉ xs) :
    divide (xs.length + (n+1)) (c::p) (xs ++ (c::p) ++ ys) rev =
      (rev.reverse ++ xs) :: divide n (c::p) ys [] := by
  induction xs generalizing rev with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,List.nil_append,List.append_nil]
    rw [List.cons_append,divide,← List.cons_append]
    simp
  | cons x xs ih =>
    have hx : x ≠ c := fun e => h (by simp [e])
    have ht : c ∉ xs := fun hm => h (List.mem_cons_of_mem _ hm)
    have hlen : (x::xs).length +(n+1) = xs.length+(n+1)+1 := by simp; omega
    rw [hlen]
    simp only [List.cons_append]
    rw [divide]
    have noSep : ((x::(xs ++ c::p ++ ys)).take (c::p).length == c::p) = false := by simp [hx]
    rw [noSep]
    simp only [Bool.false_eq_true,ite_false]
    rw [ih (x::rev) ht]
    simp [List.reverse_cons,List.append_assoc]

private theorem divide_exact_fuel623 (n m : Nat) (c : Char) (p xs rev : List Char)
    (hn : xs.length ≤ n) (hm : xs.length ≤ m) :
    divide n (c::p) xs rev = divide m (c::p) xs rev := by
  induction n generalizing m xs rev with
  | zero =>
    have hnil : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    cases m <;> simp [divide]
  | succ n ih =>
    cases xs with
    | nil => cases m <;> simp [divide]
    | cons x xs =>
      cases m with
      | zero => simp at hm
      | succ m =>
        simp only [divide]
        split
        · congr 1
          apply ih
          · simp only [List.length_drop,List.length_cons] at *; omega
          · simp only [List.length_drop,List.length_cons] at *; omega
        · apply ih <;> (simp only [List.length_cons] at *; omega)

theorem splitAll_after_clean_token623 (c : Char) (p : List Char) (x y sep : String)
    (hs : sep.toList = c::p) (hx : c ∉ x.toList) :
    splitAll (x ++ sep ++ y) sep = x :: splitAll y sep := by
  have len : (x.toList ++ (c::p) ++ y.toList).length =
      x.toList.length+(p.length + y.toList.length + 1) := by simp <;> omega
  unfold splitAll
  simp only [String.toList_append,hs]
  rw [len,divide_token_cut623 _ c p x.toList y.toList [] hx]
  simp only [List.map_cons,List.reverse_nil,List.nil_append,String.ofList_toList]
  rw [divide_exact_fuel623 (p.length + y.toList.length) y.toList.length c p y.toList []
    (by omega) (Nat.le_refl _)]

theorem splitAll_clean_token623 (c : Char) (p : List Char) (x sep : String)
    (hs : sep.toList = c::p) (hx : c ∉ x.toList) : splitAll x sep = [x] := by
  unfold splitAll
  change List.map String.ofList (divide x.toList.length sep.toList x.toList []) = [x]
  have hdiv : divide x.toList.length (c::p) x.toList [] = [x.toList] := by
    simpa using divide_token_stop623 0 c p x.toList [] hx
  rw [hs,hdiv]
  simp

theorem split2_clean_tokens623 (c : Char) (p : List Char) (x y sep : String)
    (hs : sep.toList = c::p) (hx : c ∉ x.toList) (hy : c ∉ y.toList) :
    split2 (x ++ sep ++ y) sep = some (x,y) := by
  unfold split2
  rw [splitAll_after_clean_token623 c p x y sep hs hx,splitAll_clean_token623 c p y sep hs hy]

theorem splitFirst_after_clean_token623 (c : Char) (p : List Char) (x y sep : String)
    (hs : sep.toList = c::p) (hx : c ∉ x.toList) :
    splitFirst (x ++ sep ++ y) sep = some (x,y) := by
  have ne : splitAll y sep ≠ [] := by
    unfold splitAll
    intro h
    exact divide_ne_nil623 y.toList.length sep.toList y.toList [] (List.map_eq_nil_iff.mp h)
  have whole := join_split_all623 y sep
  unfold splitFirst
  rw [splitAll_after_clean_token623 c p x y sep hs hx]
  cases eq : splitAll y sep with
  | nil => contradiction
  | cons a tl =>
    rw [eq] at whole
    change some (x,String.intercalate sep (a::tl)) = some (x,y)
    rw [whole]


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
