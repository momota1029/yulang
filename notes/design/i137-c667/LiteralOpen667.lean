import LiteralRun667

namespace Dots.I137.C667.Quotes
open Dots.I137.C666.DocJudge

def fromOpener (s : List Char) : Option LiteralStep :=
  match consumeOpener (quoteRun s) with
  | none => none
  | some (w,m) => some (addPrefix (s.take w) (bodyRun m (s.drop w)))

theorem consumeOpener_bounded (run w : Nat) (m : Mode)
    (h : consumeOpener run = some (w,m)) : 0 < w ∧ w ≤ run := by
  cases run with
  | zero => simp [consumeOpener] at h
  | succ run =>
    cases run with
    | zero => simp [consumeOpener] at h; omega
    | succ run =>
      cases run with
      | zero => simp [consumeOpener] at h; omega
      | succ run =>
        simp [consumeOpener] at h
        omega

theorem admitted_opener_exact_ascii_bytes (s : String) (w : Nat) (m : Mode)
    (selected : consumeOpener (quoteRun s.toList) = some (w,m)) :
    s.toUTF8.data.toList.take w = List.replicate w 34 := by
  have width := (consumeOpener_bounded _ _ _ selected).2
  have a := (exact_quote_prefix s.toList).1
  have cut : (encode s.toList).take w = ((encode s.toList).takeWhile byteQuote).take w := by
    have length : w ≤ ((encode s.toList).takeWhile byteQuote).length := by simpa [a] using width
    have partition : (encode s.toList).takeWhile byteQuote ++
        (encode s.toList).dropWhile byteQuote = encode s.toList := List.takeWhile_append_dropWhile
    calc
      _ = ((encode s.toList).takeWhile byteQuote ++ (encode s.toList).dropWhile byteQuote).take w :=
        congrArg (List.take w) partition.symm
      _ = _ := List.take_append_of_le_length length
  rw [raw_bytes_are_encoded,cut,a,List.take_replicate]
  rw [Nat.min_eq_left width]

theorem from_opener_partition (s : List Char) (p : LiteralStep) (h : fromOpener s = some p) :
    p.owned ++ p.rest = s := by
  unfold fromOpener at h
  split at h
  · contradiction
  · rename_i w m e
    have returned := Option.some.inj h
    subst p
    have path := (body_exact_path m (s.drop w) _).mp rfl
    have cut := path_preserves_source _ _ _ path
    simp [addPrefix,List.append_assoc,cut,List.take_append_drop]

theorem from_opener_never_budget (s : List Char) (p : LiteralStep) (h : fromOpener s = some p) :
    p.kind ≠ .budget := by
  unfold fromOpener at h
  split at h
  · contradiction
  · rename_i w m e
    have returned := Option.some.inj h
    subst p
    exact body_run_never_budget _ _

theorem from_opener_exact_native_ranges (s : String) (p : LiteralStep)
    (h : fromOpener s.toList = some p) :
    s.toUTF8.data.toList.take (utf8Width p.owned) = encode p.owned ∧
    s.toUTF8.data.toList.drop (utf8Width p.owned) = encode p.rest := by
  have equal := congrArg encode (from_opener_partition _ _ h)
  rw [← encode_width,raw_bytes_are_encoded]
  simp only [encode,List.flatMap_append] at equal
  change (encode s.toList).take (encode p.owned).length = encode p.owned ∧
    (encode s.toList).drop (encode p.owned).length = encode p.rest
  have e : encode p.owned ++ encode p.rest = encode s.toList := equal
  rw [← e]
  simp

theorem no_ascii_quote_no_candidate (s : List Char) (h : quoteRun s = 0) :
    fromOpener s = none := by simp [fromOpener,h,consumeOpener]

#print axioms consumeOpener_bounded
#print axioms admitted_opener_exact_ascii_bytes
#print axioms from_opener_partition
#print axioms from_opener_never_budget
#print axioms from_opener_exact_native_ranges
#print axioms no_ascii_quote_no_candidate

end Dots.I137.C667.Quotes
