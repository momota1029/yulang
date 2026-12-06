import Yulang.I137C663Gap

namespace WordDispatch663

inductive Site where
  | nud | field
  deriving DecidableEq, Repr

inductive Item where
  | identifier (name : String)
  | operator (name : String) (led : Bool)
  deriving DecidableEq, Repr

def nudKeyword (name : String) : Bool := ["if","case","catch"].contains name

/-- The projected word path of the pinned expression scanner. Its word
has already been acquired at a maximal identifier boundary; no grammar
decision is made by this acquisition. Only NUD reserves the three
verbatim spellings before looking at dynamic operators. -/
def acquire (site : Site) (word : String) (dynamicMatch : Option Bool) : Item :=
  if site == .nud && nudKeyword word then .identifier word
  else match dynamicMatch with
    | some led => .operator word led
    | none => .identifier word

inductive Dispatch where
  | fieldName | fieldRecover | ifExpression | caseExpression | catchExpression
  | ordinaryIdentifier | otherOperator
  deriving DecidableEq, Repr

/-- Within a field-name slot a boundary or gap prevents accept. NUD's
contextual branch is distinct and precedes emitting a bare Identifier. -/
def useItem (site : Site) (boundary gap : Bool) : Item → Dispatch :=
  match site with
  | .field => fun
    | .identifier _ => if boundary || gap then .fieldRecover else .fieldName
    | .operator .. => .fieldRecover
  | .nud => fun
    | .identifier name =>
      if name == "if" then .ifExpression else if name == "case" then .caseExpression
      else if name == "catch" then .catchExpression else .ordinaryIdentifier
    | .operator .. => .otherOperator

theorem empty_table_accepts_each_field_word (word : String) :
    useItem .field false false (acquire .field word none) = .fieldName := rfl

theorem field_word_exact (word : String) (dynamic : Option Bool) (boundary gap : Bool) :
    useItem .field boundary gap (acquire .field word dynamic) = .fieldName ↔
      dynamic = none ∧ boundary = false ∧ gap = false := by
  cases dynamic <;> cases boundary <;> cases gap <;> simp [useItem,acquire]

theorem keyword_nud_reservation_wins (word : String) (dyn : Option Bool)
    (kw : nudKeyword word = true) :
    acquire .nud word dyn = .identifier word := by simp [acquire,kw]

theorem fixed_if_and_prefix_if_use_different_branches (dyn : Option Bool) :
    useItem .field false false (acquire .field "if" none) = .fieldName ∧
    useItem .nud false false (acquire .nud "if" dyn) = .ifExpression := by
  exact ⟨rfl,by rw [keyword_nud_reservation_wins "if" dyn (by decide)]; rfl⟩

theorem operator_hit_displaces_field_but_not_nud_keyword (led : Bool) :
    useItem .field false false (acquire .field "if" (some led)) = .fieldRecover ∧
    useItem .nud false false (acquire .nud "if" (some led)) = .ifExpression := by
  exact ⟨rfl,(fixed_if_and_prefix_if_use_different_branches (some led)).2⟩

/-- This token-kind predicate is not a syntax theorem for a complete
argument; it can also hold for a reserved NUD word such as if. -/
def identifierNud : Item → Bool
  | .identifier _ => true
  | _ => false

theorem identifier_token_not_enough_for_bare_argument :
    identifierNud (acquire .nud "if" none) = true ∧
      useItem .nud false false (acquire .nud "if" none) ≠ .ordinaryIdentifier := by decide +kernel

end WordDispatch663

#print axioms WordDispatch663.empty_table_accepts_each_field_word
#print axioms WordDispatch663.field_word_exact
#print axioms WordDispatch663.keyword_nud_reservation_wins
#print axioms WordDispatch663.fixed_if_and_prefix_if_use_different_branches
#print axioms WordDispatch663.operator_hit_displaces_field_but_not_nud_keyword
#print axioms WordDispatch663.identifier_token_not_enough_for_bare_argument
