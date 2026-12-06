import Lean

namespace I137OperatorRow662

/-- A direct translation of the small LED fixity decision table only
(not of lexer acquisition, trivia, recovery, or the full parser). -/
inductive Fixity where
  | prefix | infix | suffix | nullfix
  deriving DecidableEq, Repr

local notation "P" => (some Fixity.prefix)
local notation "I" => (some Fixity.infix)
local notation "S" => (some Fixity.suffix)
local notation "N" => (some Fixity.nullfix)
local notation "X" => (none : Option Fixity)

def cells : Array (Array (Option Fixity)) := #[
  #[X,X,X,X], #[P,P,P,P], #[I,I,I,I], #[I,I,P,I],
  #[S,S,S,S], #[X,S,P,X], #[I,S,I,I], #[I,S,P,I],
  #[N,N,N,N], #[P,N,P,N], #[I,I,I,N], #[I,I,P,N],
  #[N,S,N,N], #[N,S,P,N], #[I,S,I,N], #[I,S,P,N]
]

def judgeTable (mask : Nat) (pre post : Bool) : Option Fixity :=
  (cells[mask]?.getD #[])[(if pre then 2 else 0) + (if post then 1 else 0)]?.join

def led (mask : Nat) (pre post hasOperand : Bool) : Option Fixity :=
  let ordinary := if hasOperand then mask else mask &&& 12
  let withoutPrefix := if post then ordinary &&& 14 else ordinary
  (judgeTable withoutPrefix pre post).orElse (fun _ => judgeTable ordinary pre post)

inductive FieldItem where
  | plainWord | tightInteger | dynamic (operator : Fixity) | boundary
  deriving DecidableEq, Repr

def admittedField (x : FieldItem) (hasGap : Bool) : Bool :=
  match x with
  | .plainWord | .tightInteger => !hasGap
  | .dynamic _ | .boundary => false

/-- For the exact word-looking suffix sites, this step applies after
the source scanner has affirmed a matched suffix-only table entry.
This table row is independent of successor choice. -/
theorem suffix_only_always_led662 (pre post hasOperand : Bool) :
    led 4 pre post hasOperand = some .suffix := by
  cases pre <;> cases post <;> cases hasOperand <;> rfl

theorem empty_table_never_led662 (pre post hasOperand : Bool) :
    led 0 pre post hasOperand = none := by
  cases pre <;> cases post <;> cases hasOperand <;> rfl

/-- Simplified fixed-dot step with complete earlier lexical decisions:
if the word matches an active operator its operator item must not be
used as a plain identifier. No claim about broader grammar follows. -/
def atPlainWord (mask : Nat) (hasGap post hasOperand : Bool) : Bool :=
  let item := match led mask hasGap post hasOperand with
    | none => FieldItem.plainWord
    | some op => FieldItem.dynamic op
  admittedField item hasGap

theorem suffix_conflicts_with_plain_field662 (post hasOperand : Bool) :
    atPlainWord 0 false post hasOperand = true ∧ atPlainWord 4 false post hasOperand = false := by
  simp [atPlainWord,empty_table_never_led662,suffix_only_always_led662,admittedField]

#print axioms suffix_only_always_led662
#print axioms empty_table_never_led662
#print axioms suffix_conflicts_with_plain_field662

end I137OperatorRow662
