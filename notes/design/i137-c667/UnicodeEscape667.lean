import EscapeOwner667

namespace Dots.I137.C667.Quotes
open Dots.I137.C666.DocJudge

def asciiHex (c : Char) : Bool :=
  decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
    (65 ≤ c.toNat ∧ c.toNat ≤ 70) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102))

def unicodeStops (m : Mode) (s : List Char) : Bool :=
  s.isEmpty || s.head? == some '}' || s.head? == some '%' ||
    (acceptedClose m (quoteRun s)).isSome

def errorCutFuel (m : Mode) : Nat → List Char → List Char × List Char
  | 0,s => ([],s)
  | _+1,[] => ([],[])
  | n+1,c::cs =>
    if unicodeStops m (c::cs) then ([],c::cs)
    else if quote c then
      let w := quoteRun (c::cs)
      let (p,r) := errorCutFuel m n ((c::cs).drop w)
      ((c::cs).take w ++ p,r)
    else let (p,r) := errorCutFuel m n cs; (c::p,r)

def errorCut (m : Mode) (s : List Char) : List Char × List Char :=
  errorCutFuel m (s.length+1) s

theorem error_cut_fuel_conserves (m : Mode) (fuel : Nat) (s : List Char) :
    (errorCutFuel m fuel s).1 ++ (errorCutFuel m fuel s).2 = s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons c cs =>
      by_cases h : unicodeStops m (c::cs) = true
      · simp [errorCutFuel,h]
      · by_cases q : quote c = true
        · simp [errorCutFuel,h,q,List.append_assoc,ih,List.take_append_drop]
        · simp [errorCutFuel,h,q,ih]

theorem error_cut_conserves (m : Mode) (s : List Char) :
    (errorCut m s).1 ++ (errorCut m s).2 = s :=
  error_cut_fuel_conserves m _ s

theorem error_cut_fuel_stops (m : Mode) (fuel : Nat) (s : List Char)
    (enough : s.length < fuel) : unicodeStops m (errorCutFuel m fuel s).2 = true := by
  induction fuel generalizing s with
  | zero => omega
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons c cs =>
      by_cases h : unicodeStops m (c::cs) = true
      · simp [errorCutFuel,h]
      · by_cases q : quote c = true
        · have nz := quote_head_width_pos c cs q
          have below : ((c::cs).drop (quoteRun (c::cs))).length < n := by
            simp only [List.length_drop,List.length_cons] at *
            omega
          simpa [errorCutFuel,h,q] using ih _ below
        · have below : cs.length < n := by simpa using enough
          simpa [errorCutFuel,h,q] using ih cs below

theorem error_cut_stops_only_at_sentinel (m : Mode) (s : List Char) :
    unicodeStops m (errorCut m s).2 = true :=
  error_cut_fuel_stops m _ s (by omega)

theorem error_prefix_empty_exact (m : Mode) (s : List Char) :
    (errorCut m s).1 = [] ↔ unicodeStops m s = true := by
  constructor
  · intro e
    have d : (errorCut m s).2 = s := by
      simpa [e] using error_cut_conserves m s
    simpa [d] using error_cut_stops_only_at_sentinel m s
  · intro h
    cases s with
    | nil => rfl
    | cons c cs => simp [errorCut,errorCutFuel,h]

structure UnicodeLocal where
  hex : List Char
  malformed : List Char
  brace : List Char
  rest : List Char
  missingHex : Bool
  missingClose : Bool
  deriving DecidableEq, Repr

/-- Local post-u-brace scanner, with no fence or owner transition. A malformed
run is not counted as absent hex as well: it has an Error payload. -/
def unicodeBody (m : Mode) (s : List Char) : UnicodeLocal :=
  let hex := s.takeWhile asciiHex
  let tail := s.dropWhile asciiHex
  let (bad,remaining) := errorCut m tail
  let missingHex := hex.isEmpty && bad.isEmpty
  match remaining with
  | '}'::after => ⟨hex,bad,['}'],after,missingHex,false⟩
  | _ => ⟨hex,bad,[],remaining,missingHex,true⟩

theorem unicode_reconstruction (m : Mode) (s : List Char) :
    let p := unicodeBody m s
    p.hex ++ p.malformed ++ p.brace ++ p.rest = s := by
  intro p
  let hex := s.takeWhile asciiHex
  let tail := s.dropWhile asciiHex
  have hexTail : hex ++ tail = s := List.takeWhile_append_dropWhile
  have span := error_cut_conserves m tail
  change (errorCut m tail).1 ++ (errorCut m tail).2 = tail at span
  dsimp [p,unicodeBody]
  change (let r := errorCut m tail; let b := r.1; let t := r.2
    let mh := hex.isEmpty && b.isEmpty
    let q := (match t with
      | '}'::after => UnicodeLocal.mk hex b ['}'] after mh false
      | _ => UnicodeLocal.mk hex b [] t mh true)
    q.hex ++ q.malformed ++ q.brace ++ q.rest) = s
  dsimp
  split
  · rename_i mask after eq
    have all := hexTail
    rw [← span,eq] at all
    simpa [List.append_assoc] using all
  · simp only [List.append_nil,List.append_assoc,span,hexTail]

theorem empty_brace_adds_only_missing_hex (m : Mode) (tail : List Char) :
    unicodeBody m ('}'::tail) = ⟨[],[],['}'],tail,true,false⟩ := by
  have no : asciiHex '}' = false := by decide
  have stop : unicodeStops m ('}'::tail) = true := by simp [unicodeStops]
  simp [unicodeBody,no,errorCut,errorCutFuel,stop]

theorem immediate_eof_has_two_missing_slots (m : Mode) :
    unicodeBody m [] = ⟨[],[],[],[],true,true⟩ := rfl

theorem immediate_percent_leaves_caller_marker (m : Mode) (tail : List Char) :
    unicodeBody m ('%'::tail) = ⟨[],[],[],'%'::tail,true,true⟩ := by
  have no : asciiHex '%' = false := by decide
  have stop : unicodeStops m ('%'::tail) = true := by simp [unicodeStops]
  simp [unicodeBody,no,errorCut,errorCutFuel,stop]

theorem immediate_close_leaves_delimiter (m : Mode) (tail : List Char)
    (close : (acceptedClose m (quoteRun ('"'::tail))).isSome = true) :
    unicodeBody m ('"'::tail) = ⟨[],[],[],'"'::tail,true,true⟩ := by
  have no : asciiHex '"' = false := by decide
  have stop : unicodeStops m ('"'::tail) = true := by simp [unicodeStops,close]
  simp [unicodeBody,no,errorCut,errorCutFuel,stop]

theorem malformed_is_never_also_missing_hex (m : Mode) (s : List Char)
    (e : (unicodeBody m s).malformed ≠ []) :
    (unicodeBody m s).missingHex = false := by
  have fields :
      (unicodeBody m s).malformed = (errorCut m (s.dropWhile asciiHex)).1 ∧
      (unicodeBody m s).missingHex =
        ((s.takeWhile asciiHex).isEmpty && (errorCut m (s.dropWhile asciiHex)).1.isEmpty) := by
    unfold unicodeBody
    dsimp
    constructor <;> split <;> rfl
  rw [fields.1] at e
  have h : (errorCut m (s.dropWhile asciiHex)).1.isEmpty = false :=
    Bool.eq_false_iff.mpr (fun x => e (List.isEmpty_iff.mp x))
  simp [fields.2,h]

#print axioms error_cut_fuel_conserves
#print axioms error_cut_conserves
#print axioms error_cut_fuel_stops
#print axioms error_cut_stops_only_at_sentinel
#print axioms error_prefix_empty_exact
#print axioms unicode_reconstruction
#print axioms empty_brace_adds_only_missing_hex
#print axioms immediate_eof_has_two_missing_slots
#print axioms immediate_percent_leaves_caller_marker
#print axioms immediate_close_leaves_delimiter
#print axioms malformed_is_never_also_missing_hex

end Dots.I137.C667.Quotes
