import Std

namespace Dots.I137.C666.DocJudge

inductive Position where
  | lineStart (column : Nat)
  | sameLine
  | nonStatement
  deriving DecidableEq, Repr

inductive Flavor where
  | line | blockOpen
  deriving DecidableEq, Repr

structure Marker where
  kind : Flavor
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

structure Match where
  marker : Marker
  trailing : Nat
  deriving DecidableEq, Repr

def hyphen (c : Char) : Bool := c == '-'
def horizontal (c : Char) : Bool := c == ' ' || c == '\t'

def newlineHead : List Char → Bool
  | '\r'::'\n'::_ | '\n'::_ => true
  | _ => false

def strictOpenSuffix (s : List Char) : Bool :=
  newlineHead (s.dropWhile horizontal)

def isStart : Position → Bool
  | .lineStart _ => true
  | _ => false

def decideMarker (run : Nat) (suffix : List Char) (origin : Nat) (pos : Position) :
    Option Marker :=
  if pos = .nonStatement then none
  else if 3 ≤ run then
    if run = 3 ∧ isStart pos = true ∧ strictOpenSuffix suffix = true then
      some ⟨.blockOpen,origin,origin+3⟩
    else none
  else if run = 2 then some ⟨.line,origin,origin+2⟩ else none

def full (s : List Char) (origin : Nat) (pos : Position) : Option Marker :=
  decideMarker (s.takeWhile hyphen).length (s.dropWhile hyphen) origin pos

def byParts (owned rest : List Char) (origin : Nat) (pos : Position) : Option Match :=
  if owned.all hyphen then
    let r := (rest.takeWhile hyphen).length
    let suffix := rest.dropWhile hyphen
    (decideMarker (owned.length+r) suffix origin pos).map
      (fun m => ⟨m,m.stop-m.start-owned.length⟩)
  else none

theorem prefixed_hyphens (owned rest : List Char) (h : owned.all hyphen = true) :
    (owned++rest).takeWhile hyphen = owned++rest.takeWhile hyphen ∧
    (owned++rest).dropWhile hyphen = rest.dropWhile hyphen := by
  induction owned with
  | nil => simp
  | cons c cs ih =>
      simp only [List.all_cons,Bool.and_eq_true] at h
      simp [h.1,(ih h.2).1,(ih h.2).2]

/-- An already-owned ASCII prefix doesn't affect the marker's full range
or acceptance. It only changes how many more marker bytes are consumed.
The input equality is an origin witness supplied by the calling Item. -/
theorem parts_exact (owned rest : List Char) (origin : Nat) (pos : Position)
    (h : owned.all hyphen = true) :
    byParts owned rest origin pos =
      (full (owned++rest) origin pos).map (fun m => ⟨m,m.stop-m.start-owned.length⟩) := by
  have e := prefixed_hyphens owned rest h
  simp [byParts,full,h,e.1,e.2]

theorem non_hyphen_owned_rejected (owned rest : List Char) (origin : Nat) (pos : Position)
    (h : owned.all hyphen = false) : byParts owned rest origin pos = none := by
  simp [byParts,h]

theorem long_run_cannot_report_line (run : Nat) (suffix : List Char) (origin : Nat)
    (pos : Position) (m : Marker) (h : 3 ≤ run)
    (got : decideMarker run suffix origin pos = some m) : m.kind ≠ .line := by
  unfold decideMarker at got
  split at got
  · contradiction
  · split at got
    · cases got
      exact fun impossible => Flavor.noConfusion impossible
    · contradiction

theorem triple_at_end_not_an_open (origin : Nat) (pos : Position) :
    decideMarker 3 [] origin pos = none := by
  by_cases h : pos = .nonStatement <;> simp [decideMarker,h,strictOpenSuffix,newlineHead]

theorem full_three_only_with_strict_suffix (trail : List Char) (origin : Nat)
    (pos : Position) (notMore : ∀ c, trail.head? = some c → c ≠ '-') :
    full ('-'::'-'::'-'::trail) origin pos =
      if isStart pos = true ∧ strictOpenSuffix trail = true then
        some ⟨.blockOpen,origin,origin+3⟩ else none := by
  have tw : trail.takeWhile hyphen = [] ∧ trail.dropWhile hyphen = trail := by
    cases trail with
    | nil => simp
    | cons c cs =>
      have e : hyphen c = false := by
        simp [hyphen, notMore c rfl]
      simp [e]
  cases pos <;> simp [full,decideMarker,isStart,hyphen,tw.1,tw.2]

#print axioms prefixed_hyphens
#print axioms parts_exact
#print axioms non_hyphen_owned_rejected
#print axioms long_run_cannot_report_line
#print axioms triple_at_end_not_an_open
#print axioms full_three_only_with_strict_suffix

end Dots.I137.C666.DocJudge
