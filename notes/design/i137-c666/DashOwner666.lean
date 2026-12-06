import Std

namespace Dots.I137.C666.DashOwner

inductive Site where
  | nud | led
  deriving DecidableEq, Repr

/-- Read-only inputs at the exact current cursor, before choosing whether
a present pair belongs to the ordinary trivia buffer. This does not
reimplement the separate document/fence judge. -/
structure Context where
  site : Site
  docLineEnd : Option Nat
  origin : Nat
  admitsDoc : Bool
  indent : Option Nat
  baseline : Nat
  judgeAccepts : Bool
  deriving Repr

def double (source : List Char) : Bool :=
  match source with
  | '-'::'-'::_ => true
  | _ => false

def triple (source : List Char) : Bool :=
  match source with
  | '-'::'-'::'-'::_ => true
  | _ => false

def inlineDoc (c : Context) (source : List Char) : Bool :=
  (c.site == .led) && c.docLineEnd.any (fun e => decide (c.origin ≤ e)) &&
    double source && !triple source

def canonicalDoc (c : Context) : Bool :=
  c.admitsDoc && (c.indent == some c.baseline) && c.judgeAccepts

def documentMarker (c : Context) (source : List Char) : Bool :=
  inlineDoc c source || canonicalDoc c

def ordinaryDash (c : Context) (source : List Char) : Bool :=
  double source && !documentMarker c source

def InlineEvidence (c : Context) (source : List Char) : Prop :=
  c.site = .led ∧ (∃ e, c.docLineEnd = some e ∧ c.origin ≤ e) ∧
    double source = true ∧ triple source = false

def CanonicalEvidence (c : Context) : Prop :=
  c.admitsDoc = true ∧ c.indent = some c.baseline ∧ c.judgeAccepts = true

theorem inline_exact (c : Context) (s : List Char) :
    inlineDoc c s = true ↔ InlineEvidence c s := by
  cases h : c.docLineEnd with
  | none => simp [inlineDoc, InlineEvidence, h]
  | some e => simp [inlineDoc, InlineEvidence, h, and_assoc]

theorem canonical_exact (c : Context) :
    canonicalDoc c = true ↔ CanonicalEvidence c := by
  simp [canonicalDoc,CanonicalEvidence,and_assoc]

theorem marker_exact (c : Context) (s : List Char) :
    documentMarker c s = true ↔ InlineEvidence c s ∨ CanonicalEvidence c := by
  simp [documentMarker,inline_exact,canonical_exact]

theorem ordinary_exact (c : Context) (s : List Char) :
    ordinaryDash c s = true ↔
      double s = true ∧ ¬ InlineEvidence c s ∧ ¬ CanonicalEvidence c := by
  simp [ordinaryDash,← Bool.not_eq_true, marker_exact, not_or]

theorem pair_classification_exclusive (c : Context) (s : List Char)
    (h : double s = true) :
    (ordinaryDash c s = true ∨ documentMarker c s = true) ∧
    ¬ (ordinaryDash c s = true ∧ documentMarker c s = true) := by
  cases x : documentMarker c s <;> simp [ordinaryDash,h,x]

def translate (d : Nat) (c : Context) : Context :=
  { c with origin := c.origin+d, docLineEnd := c.docLineEnd.map (·+d) }

theorem both_positions_rebase (d : Nat) (c : Context) (s : List Char) :
    ordinaryDash (translate d c) s = ordinaryDash c s := by
  cases t : c.docLineEnd with
  | none => simp [translate,ordinaryDash,documentMarker,inlineDoc,canonicalDoc,t]
  | some endAt =>
    simp [translate,ordinaryDash,documentMarker,inlineDoc,canonicalDoc,t]

theorem triple_not_inline (c : Context) (tail : List Char) :
    inlineDoc c ('-'::'-'::'-'::tail) = false := by
  simp [inlineDoc,triple]

theorem triple_can_still_be_canonical (c : Context) (tail : List Char)
    (separateJudge : CanonicalEvidence c) :
    documentMarker c ('-'::'-'::'-'::tail) = true := by
  simp [documentMarker,triple_not_inline,(canonical_exact c).mpr separateJudge]

def atLimit : Context := ⟨.led,some 40,40,false,none,0,false⟩

theorem moving_only_origin_can_flip (tail : List Char) :
    let s := '-'::'-'::' '::tail
    ordinaryDash atLimit s = false ∧
    ordinaryDash {atLimit with origin := 41} s = true ∧
    ordinaryDash (translate 1 atLimit) s = false := by
  intro s
  exact ⟨rfl,rfl,rfl⟩

#print axioms inline_exact
#print axioms canonical_exact
#print axioms marker_exact
#print axioms ordinary_exact
#print axioms pair_classification_exclusive
#print axioms both_positions_rebase
#print axioms triple_not_inline
#print axioms triple_can_still_be_canonical
#print axioms moving_only_origin_can_flip

end Dots.I137.C666.DashOwner
