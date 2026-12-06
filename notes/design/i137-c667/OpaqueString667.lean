import QuoteWidth667

namespace Dots.I137.C667.Quotes
open Dots.I137.C666.DocJudge

inductive Ending where
  | closed | eof | percent | budget
  deriving DecidableEq, Repr

structure Hop where
  read : List Char
  rest : List Char
  endKind : Option Ending
  deriving DecidableEq, Repr

/-- One frame of the opaque recovery lexer, after the opener was already
selected. No fence is active. Unescaped percent is deliberately handed
to a caller rather than modeled as ordinary text or closing the string. -/
def hop (m : Mode) (input : List Char) : Hop :=
  match input with
  | [] => ⟨[],[],some .eof⟩
  | c::rest =>
    if quote c then
      match acceptedClose m (quoteRun input) with
      | some n => ⟨input.take n,input.drop n,some .closed⟩
      | none => ⟨input.take (quoteRun input),input.drop (quoteRun input),none⟩
    else if c = '\\' then ⟨c::rest.take 1,rest.drop 1,none⟩
    else if c = '%' then ⟨[],input,some .percent⟩
    else ⟨[c],rest,none⟩

theorem hop_conserves (m : Mode) (input : List Char) :
    (hop m input).read ++ (hop m input).rest = input := by
  cases input with
  | nil => rfl
  | cons c cs =>
    by_cases q : quote c = true
    · cases close : acceptedClose m (quoteRun (c::cs)) <;>
        simp [hop,q,close,List.take_append_drop]
    · simp only [hop,ite_eq_right q]
      by_cases bs : c = '\\'
      · simp only [ite_eq_left bs,List.cons_append,List.take_append_drop]
      · by_cases percent : c = '%' <;> simp [bs,percent]

theorem quote_head_width_pos (c : Char) (cs : List Char) (q : quote c = true) :
    0 < quoteRun (c::cs) := by simp [quoteRun,q]

theorem hop_advance_shrinks (m : Mode) (input : List Char) (h : (hop m input).endKind = none) :
    (hop m input).rest.length < input.length := by
  cases input with
  | nil => simp [hop] at h
  | cons c cs =>
    by_cases q : quote c = true
    · cases close : acceptedClose m (quoteRun (c::cs)) with
      | some n => simp [hop,q,close] at h
      | none =>
        simp only [hop,q,ite_true,close,List.length_drop,List.length_cons]
        have p := quote_head_width_pos c cs q
        omega
    · simp only [hop,ite_eq_right q] at h ⊢
      by_cases bs : c = '\\'
      · simp only [ite_eq_left bs,List.length_drop,List.length_cons]
        omega
      · by_cases pct : c = '%'
        · simp [pct] at h
        · simp [bs,pct]

structure Packet where
  read : List Char
  rest : List Char
  endKind : Ending
  deriving DecidableEq, Repr

def bounded (m : Mode) : Nat → List Char → Packet
  | 0, input => ⟨[],input,.budget⟩
  | n+1, input =>
    let h := hop m input
    match h.endKind with
    | some endKind => ⟨h.read,h.rest,endKind⟩
    | none =>
      let tail := bounded m n h.rest
      ⟨h.read++tail.read,tail.rest,tail.endKind⟩

def scan (m : Mode) (input : List Char) : Packet := bounded m (input.length+1) input

theorem bounded_conserves (m : Mode) (fuel : Nat) (input : List Char) :
    (bounded m fuel input).read ++ (bounded m fuel input).rest = input := by
  induction fuel generalizing input with
  | zero => rfl
  | succ n ih =>
    cases h : (hop m input).endKind with
    | some k => simpa only [bounded,h] using hop_conserves m input
    | none =>
      simpa only [bounded,h,List.append_assoc,ih] using hop_conserves m input

theorem hop_never_budget (m : Mode) (input : List Char) :
    (hop m input).endKind ≠ some .budget := by
  cases input with
  | nil => simp [hop]
  | cons c cs =>
    by_cases q : quote c = true
    · cases a : acceptedClose m (quoteRun (c::cs)) <;> simp [hop,q,a]
    · simp only [hop,ite_eq_right q]
      by_cases esc : c = '\\'
      · simp [esc]
      · by_cases pct : c = '%' <;> simp [esc,pct]

theorem bounded_enough_never_budget (m : Mode) (fuel : Nat) (input : List Char)
    (enough : input.length < fuel) : (bounded m fuel input).endKind ≠ .budget := by
  induction fuel generalizing input with
  | zero => omega
  | succ n ih =>
    cases h : (hop m input).endKind with
    | some k =>
      intro e
      simp only [bounded,h] at e
      exact hop_never_budget m input (e ▸ h)
    | none =>
      simp only [bounded,h]
      apply ih
      have smaller := hop_advance_shrinks m input h
      omega

theorem scan_never_budget (m : Mode) (input : List Char) : (scan m input).endKind ≠ .budget :=
  bounded_enough_never_budget m (input.length+1) input (by omega)

theorem scan_raw_partition (m : Mode) (input : String) :
    encode (scan m input.toList).read ++ encode (scan m input.toList).rest =
      input.toUTF8.data.toList := by
  have p : (scan m input.toList).read ++ (scan m input.toList).rest = input.toList :=
    bounded_conserves m _ _
  calc
    _ = encode ((scan m input.toList).read ++ (scan m input.toList).rest) := by simp [encode]
    _ = _ := (congrArg encode p).trans (raw_bytes_are_encoded input).symm

theorem scan_stops_at_unescaped_percent (m : Mode) (tail : List Char) :
    scan m ('%'::tail) = ⟨[],'%'::tail,.percent⟩ := by
  simp [scan,bounded,hop,quote]

theorem escape_one_whole_scalar (m : Mode) (target : Char) (tail : List Char) :
    hop m ('\\'::target::tail) = ⟨['\\',target],tail,none⟩ := by
  simp [hop,quote]

#print axioms hop_conserves
#print axioms quote_head_width_pos
#print axioms hop_advance_shrinks
#print axioms bounded_conserves
#print axioms hop_never_budget
#print axioms bounded_enough_never_budget
#print axioms scan_never_budget
#print axioms scan_raw_partition
#print axioms scan_stops_at_unescaped_percent
#print axioms escape_one_whole_scalar

end Dots.I137.C667.Quotes
