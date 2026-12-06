import PrefixExplain663

namespace PrefixLinear663

open I137Prefix661 I137Prefix663 PrefixExplain663

/-- The lexical event is the width certificate on the original scalar
tape: only the three comment delimiters consume a second scalar. -/
def width : Event → Nat
  | .lineOpen | .blockOpen | .blockClose => 2
  | _ => 1

theorem read_width_exact (m : Region) (c : Char) (cs : List Char) :
    let (tag,rest) := readEvent m c cs
    rest = (c::cs).drop (width tag) := by
  cases m <;> simp only [readEvent]
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split <;> rfl
  · split <;> rfl
  · split
    · rfl
    · split <;> rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · split <;> rfl

theorem take_width_for_event (m : Region) (c : Char) (cs : List Char) :
    let (tag,rest) := readEvent m c cs
    (c::cs).take ((c::cs).length-rest.length) = (c::cs).take (width tag) := by
  have e := read_width_exact m c cs
  obtain ⟨tag,r,h⟩ : ∃ tag r, readEvent m c cs = (tag,r) := ⟨_,_,rfl⟩
  simp only [h] at e ⊢
  rw [e,List.length_drop]
  by_cases le : width tag ≤ (c::cs).length
  · congr 1
    omega
  · have eq : (c::cs).length - ((c::cs).length - width tag) = (c::cs).length := by omega
    rw [eq,List.take_of_length_le (by omega),List.take_of_length_le (by omega)]

/-- Tail-recursive explainer retaining a reversed prefix. Every step
inspects at most two scalars and adds them once to the accumulator.
The only reversal is for the returned source explanation. -/
def explainFast : Nat → State → List Char → List Char → Except Block State
  | _, s, [], _ => .ok s
  | 0, _, c::cs, rev => .error ⟨rev.reverse,c,cs,.fuelLimit⟩
  | n+1, s, c::cs, rev =>
    match explicit s.mode c cs with
    | some fault => .error ⟨rev.reverse,c,cs,fault⟩
    | none =>
      let (tag,r) := readEvent s.mode c cs
      match update s tag with
      | none => .error ⟨rev.reverse,c,cs,.inheritedLexicalEnvelope⟩
      | some t => explainFast n t r (((c::cs).take (width tag)).reverse ++ rev)

def accumulate (rev : List Char) : Except Block State → Except Block State
  | .ok s => .ok s
  | .error b => .error {b with left := rev.reverse ++ b.left}

theorem fast_explanation_exact (fuel : Nat) (s : State) (xs rev : List Char) :
    explainFast fuel s xs rev = accumulate rev (explain fuel s xs) := by
  induction fuel generalizing s xs rev with
  | zero => cases xs <;> simp [explainFast,explain,accumulate]
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons c cs =>
      cases b : explicit s.mode c cs with
      | some x => simp [explainFast,explain,b,accumulate]
      | none =>
        obtain ⟨tag,rest,h⟩ : ∃ tag rest, readEvent s.mode c cs = (tag,rest) := ⟨_,_,rfl⟩
        have same := take_width_for_event s.mode c cs
        simp only [h] at same
        simp only [explainFast,explain,b,h]
        cases up : update s tag with
        | none => simp [accumulate]
        | some t =>
          change explainFast n t rest (((c::cs).take (width tag)).reverse ++ rev) =
            accumulate rev (match explain n t rest with
              | .ok f => .ok f
              | .error block => .error {block with
                  left := (c::cs).take ((c::cs).length-rest.length) ++ block.left})
          rw [ih,same]
          cases explain n t rest <;> simp [accumulate,List.append_assoc]

theorem explain_fast_empty_exact (fuel : Nat) (s : State) (xs : List Char) :
    explainFast fuel s xs [] = explain fuel s xs := by
  rw [fast_explanation_exact]
  cases x : explain fuel s xs <;> simp [accumulate]

end PrefixLinear663

#print axioms PrefixLinear663.read_width_exact
#print axioms PrefixLinear663.take_width_for_event
#print axioms PrefixLinear663.fast_explanation_exact
#print axioms PrefixLinear663.explain_fast_empty_exact
