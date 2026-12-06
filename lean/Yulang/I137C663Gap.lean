import Lean

namespace I137Gap663

/-- No fence/Yumark quote prefix in this scope. Payload presence and
preceding stop tests belong to the caller, not to an indentation summary. -/
inductive Trivia where
  | horizontal (text : List Char)
  | newline (text : List Char)
  | lineComment (text : List Char)
  | blockComment (text : List Char)
  deriving DecidableEq, Repr

def Trivia.bytes : Trivia → List Char
  | .horizontal s | .newline s | .lineComment s | .blockComment s => s

structure Layout where
  saw : Bool := false
  atStart : Bool := false
  columns : Nat := 0
  deriving DecidableEq, Repr

def Layout.view (s : Layout) : Option Nat :=
  if s.saw then some s.columns else none

/-- The typed ordinary-trivia fold used by Item LeadingView. Comment texts
are opaque here, even if they contain CR or LF. Tabs count as one scalar. -/
def logicalStep (s : Layout) : Trivia → Layout
  | .newline _ => ⟨true,true,0⟩
  | .horizontal xs => if s.atStart then {s with columns := s.columns + xs.length}
                      else {s with atStart := false}
  | _ => {s with atStart := false}

def indentation (trivia : List Trivia) : Option Nat :=
  (trivia.foldl logicalStep {}).view

def horizontal (c : Char) : Bool := c == ' ' || c == '\t'

/-- The raw source-only fold in lexical/trivia.rs when comment contents
are not opaque. A line break in a block comment is visible to this path. -/
def physicalStep (s : Layout) (c : Char) : Layout :=
  if c = '\r' ∨ c = '\n' then ⟨true,true,0⟩
  else if horizontal c && s.atStart then {s with columns := s.columns + 1}
  else {s with atStart := false}

def rawIndentation (trivia : List Trivia) : Option Nat :=
  ((trivia.flatMap Trivia.bytes).foldl physicalStep {}).view

/-- A line break in any raw part is a different predicate from a newline
token. Neither should be reconstructed merely from the parser owner path. -/
def hasRawBreak (trivia : List Trivia) : Bool :=
  trivia.any (fun t => t.bytes.any (fun c => c == '\r' || c == '\n'))

def hasLineFeed (trivia : Trivia) : Bool :=
  match trivia with
  | .newline xs => xs.getLast? == some '\n'
  | _ => false

theorem horizontal_inline_no_indentation (cs : List Char) :
    indentation [.horizontal cs] = none := by rfl

theorem newline_horizontal_exact (nl cs : List Char) :
    indentation [.newline nl, .horizontal cs] = some cs.length := by simp [indentation,logicalStep,Layout.view]

theorem comment_contents_logical_opaque (pre suffix : List Trivia) (a b : List Char) :
    indentation (pre ++ .blockComment a :: suffix) =
      indentation (pre ++ .blockComment b :: suffix) := by
  simp [indentation, List.foldl_append, logicalStep]

theorem one_cr_is_newline_not_physical_lf :
    indentation [.newline ['\r']] = some 0 ∧
      hasLineFeed (.newline ['\r']) = false ∧
      hasRawBreak [.newline ['\r']] = true := by decide +kernel

theorem raw_logical_separate_on_ordinary_block :
    let block := Trivia.blockComment "/* 日\n */".toList
    indentation [block] = none ∧ rawIndentation [block] = some 1 ∧
      hasLineFeed block = false ∧ hasRawBreak [block] = true := by decide +kernel

/-- Greedy horizontal scan of the original input. It never admits a
non-ASCII spacing character as an ordinary horizontal separator. -/
def splitHorizontal (cs : List Char) : List Char × List Char :=
  (cs.takeWhile horizontal, cs.dropWhile horizontal)

private theorem split_prepend (xs rest : List Char)
    (good : xs.all horizontal = true)
    (boundary : ∀ c, rest.head? = some c → horizontal c = false) :
    splitHorizontal (xs ++ rest) = (xs,rest) := by
  induction xs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      have stop := boundary c rfl
      simp [splitHorizontal,stop]
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at good
    obtain ⟨hx,hxs⟩ := good
    have e := ih hxs
    have l := congrArg Prod.fst e
    have r := congrArg Prod.snd e
    simp [splitHorizontal,hx] at l r ⊢
    exact ⟨l,r⟩

theorem split_before_paren (gap rest : List Char) (good : gap.all horizontal = true) :
    splitHorizontal (gap ++ '('::rest) = (gap,'('::rest) :=
  split_prepend gap ('('::rest) good (by
    intro c e
    simp at e
    subst c
    rfl)

def horizontalParts (gap : List Char) : List Trivia :=
  match gap with
  | [] => []
  | _::_ => [.horizontal gap]

/-- This is Item's predicate exactly within the scope of ordinary parts.
A nonempty comment-only gap is not adjacency, even with no newline. -/
def grammarEmpty (leading : List Trivia) : Bool := leading.isEmpty

inductive Mode where
  | all | none
  deriving DecidableEq, Repr

def indentationContinues (baseline : Nat) (leading : List Trivia) : Bool :=
  (indentation leading).all (fun n => baseline < n)

def mlArgument (nud : Bool) (baseline : Nat) (mode : Mode) (leading : List Trivia) : Bool :=
  if !nud || grammarEmpty leading || mode == .none then false
  else indentationContinues baseline leading

inductive TailChoice where
  | adjacentCall | mlArgument | returnItem
  deriving DecidableEq, Repr

/-- The projected LParen dispatch, after earlier return/recovery branches.
The three preceding early exits are bundled here as one Boolean result;
they are not assumed absent by the final I-137 theorem (unselected). -/
def parenChoice (priorReturn : Bool) (baseline : Nat) (mode : Mode)
    (leading : List Trivia) : TailChoice :=
  if priorReturn then .returnItem
  else if grammarEmpty leading then .adjacentCall
  else if mlArgument true baseline mode leading then .mlArgument
  else .returnItem

/-- Declaration of the local positive condition, separate from the Boolean
dispatcher. A premises-free parser theorem would also derive the payload,
mode and prior decisions from the original parse state. -/
def LocallyML (priorReturn : Bool) (baseline : Nat) (mode : Mode)
    (leading : List Trivia) : Prop :=
  priorReturn = false ∧ mode = .all ∧ leading ≠ [] ∧
    ∀ n, indentation leading = some n → baseline < n

theorem ml_gap_characterization (priorReturn : Bool) (baseline : Nat)
    (mode : Mode) (leading : List Trivia) :
    parenChoice priorReturn baseline mode leading = .mlArgument ↔
      LocallyML priorReturn baseline mode leading := by
  cases priorReturn <;> cases mode <;> cases leading with
  | nil => simp [parenChoice,grammarEmpty,LocallyML]
  | cons t ts =>
    simp only [parenChoice,grammarEmpty,List.isEmpty_cons,mlArgument, LocallyML]
    all_goals try (simp; done)
    all_goals cases e : indentation (t::ts) <;> simp [indentationContinues,e]
    all_goals split <;> simp_all

theorem raw_tail_paren (gap rest : List Char) (baseline : Nat)
    (good : gap.all horizontal = true) :
    let trivia := horizontalParts (splitHorizontal (gap ++ '('::rest)).1
    parenChoice false baseline .all trivia =
      (if gap = [] then .adjacentCall else .mlArgument) := by
  rw [split_before_paren gap rest good]
  cases gap <;> rfl

theorem no_ml_mode_no_gap_dispatch (base : Nat) (gap : List Char) :
    parenChoice false base .none (horizontalParts gap) =
      (if gap = [] then .adjacentCall else .returnItem) := by
  cases gap <;> rfl

theorem equal_baseline_returns (n : Nat) (parts : List Trivia)
    (h : indentation parts = some n) :
    parenChoice false n .all parts = .returnItem := by
  cases parts with
  | nil => simp [indentation,Layout.view] at h
  | cons t ts =>
    simp [parenChoice,grammarEmpty,mlArgument,indentationContinues,h]

theorem block_only_gap_not_adjacency (base : Nat) (text : List Char) :
    parenChoice false base .all [.blockComment text] = .mlArgument := by rfl

theorem block_only_gap_not_newline_layout (base : Nat) :
    let trivia := [Trivia.blockComment "/* 日\n */".toList]
    rawIndentation trivia = some 1 ∧
      parenChoice false base .all trivia = .mlArgument := by
  exact ⟨by decide +kernel, block_only_gap_not_adjacency _ _⟩

theorem unicode_nbsp_not_horizontal (r : List Char) :
    splitHorizontal ((Char.ofNat 160)::r) = ([], (Char.ofNat 160)::r) := rfl

end I137Gap663
