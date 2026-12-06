import CoarseProbe668
namespace Dots.I137.C668
open Dots.I137.C667.Mask

structure OwnedBytes where
  owned : List UInt8
  rest : List UInt8
  deriving DecidableEq, Repr

def prependBytes (p : List UInt8) (q : OwnedBytes) : OwnedBytes :=
  ⟨p++q.owned,q.rest⟩

def value (b : UInt8) : Option Nat :=
  let c := b.toNat
  if 48 ≤ c ∧ c ≤ 57 then some (c-48)
  else if 65 ≤ c ∧ c ≤ 70 then some (c-65+10)
  else if 97 ≤ c ∧ c ≤ 102 then some (c-97+10)
  else none

def digit (base : Nat) (b : UInt8) : Bool :=
  (value b).any (fun v => decide (v < base))

/-- Only the source spellings and consumption are modeled, not conversion
to number values. A separator belongs only if immediately followed by
one digit in the same radix. -/
def digitTail (radix : Nat) : Nat → List UInt8 → OwnedBytes
  | 0,s => ⟨[],s⟩
  | _+1,[] => ⟨[],[]⟩
  | f+1,c::s =>
    if digit radix c then prependBytes [c] (digitTail radix f s)
    else if c = 95 then
      match s with
      | d::rest => if digit radix d then prependBytes [c,d] (digitTail radix f rest)
                   else ⟨[],c::s⟩
      | [] => ⟨[],[c]⟩
    else ⟨[],c::s⟩

inductive DigitTrace (radix : Nat) : List UInt8 → List UInt8 → List UInt8 → Prop
  | nil : DigitTrace radix [] [] []
  | stop {c cs} : digit radix c = false →
      (c = 95 → ∀ d r, cs = d::r → digit radix d = false) →
      DigitTrace radix (c::cs) [] (c::cs)
  | one {c cs a b} : digit radix c = true → DigitTrace radix cs a b →
      DigitTrace radix (c::cs) (c::a) b
  | two {d cs a b} : digit radix 95 = false → digit radix d = true →
      DigitTrace radix cs a b → DigitTrace radix (95::d::cs) (95::d::a) b

theorem digit_tail_sound (radix fuel : Nat) (s : List UInt8) (n : s.length ≤ fuel) :
    DigitTrace radix s (digitTail radix fuel s).owned (digitTail radix fuel s).rest := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | nil => exact .nil
    | cons x xs => simp at n
  | succ f ih =>
    cases s with
    | nil => exact .nil
    | cons c cs =>
      by_cases cd : digit radix c = true
      · simpa [digitTail,cd,prependBytes] using DigitTrace.one cd (ih cs (by simp at n; omega))
      · have cn : digit radix c = false := Bool.eq_false_iff.mpr cd
        by_cases u : c = 95
        · subst c
          cases cs with
          | nil =>
            simpa [digitTail,cn] using (DigitTrace.stop (cs:=[]) cn (by simp))
          | cons d cs =>
            by_cases dd : digit radix d = true
            · simpa [digitTail,cn,dd,prependBytes] using DigitTrace.two cn dd (ih cs (by simp at n; omega))
            · have dn : digit radix d = false := Bool.eq_false_iff.mpr dd
              have st : DigitTrace radix (95::d::cs) [] (95::d::cs) :=
                .stop cn (by intro _ x r eq; cases eq; exact dn)
              simpa [digitTail,cn,dn] using st
        · have st : DigitTrace radix (c::cs) [] (c::cs) := .stop cn (by simp [u])
          simpa [digitTail,cn,u] using st

theorem digit_tail_complete {radix : Nat} {s a b : List UInt8} (d : DigitTrace radix s a b)
    (fuel : Nat) (n : s.length ≤ fuel) : digitTail radix fuel s = ⟨a,b⟩ := by
  induction d generalizing fuel with
  | nil => cases fuel <;> rfl
  | @stop c cs nodig noSep =>
    cases fuel with
    | zero => simp at n
    | succ f =>
      by_cases e : c = 95
      · subst c
        cases cs with
        | nil => simp [digitTail,nodig]
        | cons x xs =>
          have dd := noSep rfl x xs rfl
          simp [digitTail,nodig,dd]
      · simp [digitTail,nodig,e]
  | @one c cs a b pos _ ih =>
    cases fuel with
    | zero => simp at n
    | succ f =>
      have sub := ih f (by simp at n; omega)
      simp [digitTail,pos,sub,prependBytes]
  | @two x cs a b no yes _ ih =>
    cases fuel with
    | zero => simp at n
    | succ f =>
      have sub := ih f (by simp at n; omega)
      simp [digitTail,no,yes,sub,prependBytes]

theorem digit_trace_partition {radix : Nat} {s a b : List UInt8} (d : DigitTrace radix s a b) :
    a++b=s := by
  induction d with
  | nil => rfl
  | stop => rfl
  | one _ _ ih => simp [ih]
  | two _ _ _ ih => simp [ih]

def digitHead (radix : Nat) : List UInt8 → Option OwnedBytes
  | [] => none
  | c::cs => if digit radix c then
      some (prependBytes [c] (digitTail radix cs.length cs))
    else none

def DigitWritten (radix : Nat) (s : List UInt8) (p : OwnedBytes) : Prop :=
  ∃ c cs a, s = c::cs ∧ digit radix c = true ∧
    DigitTrace radix cs a p.rest ∧ p.owned = c::a

theorem digit_head_exact (radix : Nat) (s : List UInt8) (p : OwnedBytes) :
    digitHead radix s = some p ↔ DigitWritten radix s p := by
  constructor
  · intro e
    cases s with
    | nil => simp [digitHead] at e
    | cons c cs =>
      by_cases yes : digit radix c = true
      · have s : prependBytes [c] (digitTail radix cs.length cs) = p := by
          simpa [digitHead,yes] using e
        subst p
        exact ⟨c,cs,_,rfl,yes,digit_tail_sound radix _ _ (Nat.le_refl _),rfl⟩
      · have f : digit radix c = false := Bool.eq_false_iff.mpr yes
        simp [digitHead,f] at e
  · rintro ⟨c,cs,a,rfl,yes,tail,owned⟩
    have e := digit_tail_complete tail cs.length (Nat.le_refl _)
    cases p
    simp_all [digitHead,prependBytes]

theorem digit_reads_owned_not_tail (radix : Nat) (s : List UInt8) (p : OwnedBytes)
    (h : digitHead radix s = some p) :
    p.owned ++ p.rest = s ∧ p.owned ≠ [] := by
  obtain ⟨c,cs,a,rfl,_,tail,h⟩ := (digit_head_exact _ _ _).mp h
  simp [h,digit_trace_partition tail]

def radixPrefix : List UInt8 → Option (List UInt8 × Nat × List UInt8)
  | 48::c::tail =>
    if c = 120 ∨ c = 88 then some ([48,c],16,tail)
    else if c = 98 ∨ c = 66 then some ([48,c],2,tail)
    else if c = 111 ∨ c = 79 then some ([48,c],8,tail)
    else none
  | _ => none

def radixAttempt (s : List UInt8) : Option OwnedBytes := do
  let (pre,base,tail) ← radixPrefix s
  let digits ← digitHead base tail
  return prependBytes pre digits

/-- on a failed radix body, retry at the actual beginning, not after
the prefix. This is the committed/rollback distinction in scan_integer. -/
def fixedInteger (s : List UInt8) : Option OwnedBytes :=
  (radixAttempt s).orElse (fun _ => digitHead 10 s)

theorem preferred_radix (s : List UInt8) (p : OwnedBytes)
    (h : radixAttempt s = some p) : fixedInteger s = some p := by simp [fixedInteger,h]

theorem decimal_rewinds_if_radix_attempt_fails (s : List UInt8)
    (none : radixAttempt s = Option.none) : fixedInteger s = digitHead 10 s := by
  simp [fixedInteger,none]

def identStart (b : UInt8) : Bool :=
  decide ((65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨
    (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨ b = 95)

def endingMark (b : UInt8) : Bool := b == 63 || b == 33

def takeMark : List UInt8 → OwnedBytes
  | [] => ⟨[],[]⟩
  | c::cs => if endingMark c then ⟨[c],cs⟩ else ⟨[],c::cs⟩

def fixedAsciiIdentifier : List UInt8 → Option OwnedBytes
  | [] => none
  | c::cs =>
    if identStart c then
      some (prependBytes (c::cs.takeWhile asciiFieldByte)
        (takeMark (cs.dropWhile asciiFieldByte)))
    else none

theorem field_id_partition (s : List UInt8) (t : OwnedBytes)
    (h : fixedAsciiIdentifier s = some t) :
    t.owned ++ t.rest = s ∧ t.owned ≠ [] := by
  cases s with
  | nil => simp [fixedAsciiIdentifier] at h
  | cons c cs =>
    by_cases yes : identStart c = true
    · have eq : prependBytes (c::cs.takeWhile asciiFieldByte)
          (takeMark (cs.dropWhile asciiFieldByte)) = t := by simpa [fixedAsciiIdentifier,yes] using h
      subst t
      have part := List.takeWhile_append_dropWhile (l:=cs) (p:=asciiFieldByte)
      have t (xs : List UInt8) : (takeMark xs).owned ++ (takeMark xs).rest = xs := by
        cases xs with
        | nil => rfl
        | cons b bs =>
          by_cases p : endingMark b = true <;> simp [takeMark,p]
      constructor
      · simp [prependBytes,List.append_assoc,t,part]
      · simp [prependBytes]
    · have no : identStart c = false := Bool.eq_false_iff.mpr yes
      simp [fixedAsciiIdentifier,no] at h

inductive FixedNameKind where | integer | identifier deriving DecidableEq, Repr

def fixedName (s : List UInt8) : Option (FixedNameKind × OwnedBytes) :=
  ((fixedInteger s).map (fun r => (.integer,r))).orElse
    (fun _ => (fixedAsciiIdentifier s).map (fun r => (.identifier,r)))

theorem fixed_name_integer_first (s : List UInt8) (t : OwnedBytes)
    (h : fixedInteger s = some t) : fixedName s = some (.integer,t) := by
  simp [fixedName,h]

theorem fixed_name_identifier_fallback (s : List UInt8) :
    fixedInteger s = none → fixedName s = (fixedAsciiIdentifier s).map (fun t => (.identifier,t)) := by
  intro h
  simp [fixedName,h]

#print axioms digit_tail_sound
#print axioms digit_tail_complete
#print axioms digit_trace_partition
#print axioms digit_head_exact
#print axioms digit_reads_owned_not_tail
#print axioms preferred_radix
#print axioms decimal_rewinds_if_radix_attempt_fails
#print axioms field_id_partition
#print axioms fixed_name_integer_first
#print axioms fixed_name_identifier_fallback


theorem radix_prefix_keeps_two_bytes (s pre tail : List UInt8) (base : Nat)
    (h : radixPrefix s = some (pre,base,tail)) :
    pre++tail = s ∧ pre.length = 2 ∧ (base = 2 ∨ base = 8 ∨ base = 16) := by
  unfold radixPrefix at h
  split at h
  · rename_i c r
    split at h
    · cases h
      simp
    · split at h
      · cases h
        simp
      · split at h
        · cases h
          simp
        · contradiction
  · contradiction

theorem fixed_integer_partition (s : List UInt8) (p : OwnedBytes)
    (read : fixedInteger s = some p) :
    p.owned ++ p.rest = s ∧ p.owned ≠ [] := by
  cases rp : radixAttempt s with
  | none =>
    have h : digitHead 10 s = some p := by simpa [fixedInteger,rp] using read
    exact digit_reads_owned_not_tail _ _ _ h
  | some t =>
    have same : t = p := by simpa [fixedInteger,rp] using read
    subst t
    unfold radixAttempt at rp
    obtain ⟨⟨pre,radix,tail⟩,prefixNom,rest⟩ := Option.bind_eq_some_iff.mp rp
    obtain ⟨q,dg,tape⟩ := Option.bind_eq_some_iff.mp rest
    have e : prependBytes pre q = p := Option.some.inj tape
    subst p
    have preOK := radix_prefix_keeps_two_bytes _ _ _ _ prefixNom
    have body := digit_reads_owned_not_tail _ _ _ dg
    refine ⟨?_,?_⟩
    · simp [prependBytes,List.append_assoc,body.1,preOK.1]
    · intro empty
      have llen := congrArg List.length empty
      simp [prependBytes,preOK.2] at llen

theorem fixed_name_boundary_bytes (s : List UInt8) (kind : FixedNameKind) (p : OwnedBytes)
    (read : fixedName s = some (kind,p)) : p.owned ++ p.rest = s ∧ p.owned ≠ [] := by
  cases integer : fixedInteger s with
  | none =>
    have h := fixed_name_identifier_fallback s integer
    rw [h] at read
    obtain ⟨x,old,e⟩ := Option.map_eq_some_iff.mp read
    have eq : x = p := congrArg Prod.snd e
    subst x
    exact field_id_partition _ _ old
  | some x =>
    have h := fixed_name_integer_first s x integer
    have e := Option.some.inj (h.symm.trans read)
    have eq : x = p := congrArg Prod.snd e
    subst x
    exact fixed_integer_partition _ _ integer

inductive FieldItem where
  | id | int | lparen | lbrace | other
  deriving DecidableEq, Repr

inductive DotDecision where
  | tupleProjection | recordProjection | fieldAccepted | fieldMissing | retry
  deriving DecidableEq, Repr

/-- Control flow after acquiring the actual Item. Flags for grammar-empty
leading trivia, a lexical boundary, and active stops have been retained,
not re-derived from a byte spelling or a caller-chosen operator policy. -/
def dotDecision (item : FieldItem) (empty payloadBoundary fixedBoundary stopped : Bool) : DotDecision :=
  if !payloadBoundary && empty && item == .lparen then .tupleProjection
  else if !payloadBoundary && empty && item == .lbrace then .recordProjection
  else if !(payloadBoundary || fixedBoundary || stopped) && (item == .id || item == .int) && empty then .fieldAccepted
  else if payloadBoundary || fixedBoundary || stopped || !empty then .fieldMissing
  else .retry

theorem admitted_name_conditions (item : FieldItem) (empty payloadBoundary fixedBoundary stopped : Bool) :
    dotDecision item empty payloadBoundary fixedBoundary stopped = .fieldAccepted ↔
    (item = .id ∨ item = .int) ∧ empty = true ∧ payloadBoundary = false ∧ fixedBoundary = false ∧ stopped = false := by
  cases item <;> cases empty <;> cases payloadBoundary <;> cases fixedBoundary <;> cases stopped <;>
    decide

theorem leading_adjacent_projection_before_field_stop (stopped : Bool) :
    dotDecision .lparen true false true stopped = .tupleProjection ∧
    dotDecision .lbrace true false true stopped = .recordProjection := by
  exact ⟨rfl,rfl⟩

#print axioms radix_prefix_keeps_two_bytes
#print axioms fixed_integer_partition
#print axioms fixed_name_boundary_bytes
#print axioms admitted_name_conditions
#print axioms leading_adjacent_projection_before_field_stop


structure FixedTailPlan where
  nameKind : FixedNameKind
  spans : Three
  deriving DecidableEq, Repr

def fixedFieldAt (raw : List UInt8) (w : Range) (opener mark : Nat) (zones : List Range) :
    Option FixedTailPlan := do
  let (kind,part) ← fixedName (raw.drop (mark+2))
  let fin := mark+2+part.owned.length
  let gap := (part.rest.takeWhile horizontalByte).length
  let arg := fin+gap
  if w.lo < opener ∧ opener < mark ∧ 0 < gap ∧ arg < w.hi ∧
      w.hi ≤ raw.length ∧ raw[opener]? = some 40 ∧ raw[arg]? = some 40 ∧ raw[w.hi-1]? = some 41 ∧
      occursAt raw [41,46] mark ∧ clearFor zones (candidateRange [41,46] mark) = true then
     some ⟨kind,⟨⟨opener,mark+1⟩,⟨mark+1,fin⟩,⟨arg,w.hi⟩⟩⟩
  else none

theorem fixed_field_physical_source (raw : List UInt8) (w : Range) (opener mark : Nat)
    (zones : List Range) (p : FixedTailPlan) (h : fixedFieldAt raw w opener mark zones = some p) :
    IntendedWindow w p.spans ∧
    ∃ part, fixedName (raw.drop (mark+2)) = some (p.nameKind,part) ∧
       ((raw.drop (mark+2)).take part.owned.length = part.owned) ∧
       (raw.drop (mark+2+part.owned.length)) = part.rest ∧
       (p.spans.field.hi = mark+2+part.owned.length) ∧
       (∀ z ∈ zones, disjoint z (candidateRange [41,46] mark)) := by
  unfold fixedFieldAt at h
  obtain ⟨⟨k,part⟩,picked,ok⟩ := Option.bind_eq_some_iff.mp h
  dsimp at ok
  split at ok
  · rename_i facts
    obtain ⟨lo,order,gap,arg,win,left,rp,close,token,clean⟩ := facts
    have eq := Option.some.inj ok
    subst p
    have owned := fixed_name_boundary_bytes _ _ _ picked
    constructor
    · unfold IntendedWindow
      dsimp
      exact ⟨lo,by omega,rfl,by omega,by omega,arg,rfl⟩
    · refine ⟨part,picked,?_,?_,rfl,(clear_exact _ _).mp clean⟩
      · rw [← owned.1]
        simp
      · rw [← List.drop_drop,← owned.1]
        simp
  · contradiction

#print axioms fixed_field_physical_source

end Dots.I137.C668
