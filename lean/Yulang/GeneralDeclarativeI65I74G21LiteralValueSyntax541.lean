import Yulang.CorePresenceGenerationModel

namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm TyTerm)

inductive LiteralEffectSyntax541 where
  | var (name : Nat)
  | empty
  | join (left right : LiteralEffectSyntax541)
  deriving DecidableEq, Repr

def quoteLiteralEffect541 : RowTerm Nat → LiteralEffectSyntax541
  | .var n => .var n
  | .empty => .empty
  | .join a b => .join (quoteLiteralEffect541 a) (quoteLiteralEffect541 b)

def unquoteLiteralEffect541 : LiteralEffectSyntax541 → RowTerm Nat
  | .var n => .var n
  | .empty => .empty
  | .join a b => .join (unquoteLiteralEffect541 a) (unquoteLiteralEffect541 b)

theorem reading_and_unreading_raw_value_effect_syntax_preserves_every_constructor541
    (r : RowTerm Nat) : unquoteLiteralEffect541 (quoteLiteralEffect541 r) = r := by
  induction r with
  | var n => rfl
  | empty => rfl
  | join a b ihA ihB =>
    change RowTerm.join (unquoteLiteralEffect541 (quoteLiteralEffect541 a))
      (unquoteLiteralEffect541 (quoteLiteralEffect541 b)) = _
    rw [ihA,ihB]

inductive LiteralValueSyntax541 where
  | var (name : Nat)
  | base (tag : Inference.Base)
  | bottom
  | top
  | union (left right : LiteralValueSyntax541)
  | inter (left right : LiteralValueSyntax541)
  | pair (left right : LiteralValueSyntax541)
  | emptyRecord
  | exactEmpty
  | required (field : Nat) (payload : LiteralValueSyntax541)
  | recordDefault (field : Nat) (source fallback : LiteralValueSyntax541)
  | record (field : Nat) (payload tail : LiteralValueSyntax541)
  | variant (tag : Nat) (payload : LiteralValueSyntax541)
  | arrow (input : LiteralValueSyntax541) (inputRow : LiteralEffectSyntax541)
      (output : LiteralValueSyntax541) (outputRow : LiteralEffectSyntax541)
  deriving DecidableEq

def quoteLiteralValue541 : TyTerm Nat → LiteralValueSyntax541
  | .var n => .var n
  | .base b => .base b
  | .bottom => .bottom
  | .top => .top
  | .union a b => .union (quoteLiteralValue541 a) (quoteLiteralValue541 b)
  | .inter a b => .inter (quoteLiteralValue541 a) (quoteLiteralValue541 b)
  | .pair a b => .pair (quoteLiteralValue541 a) (quoteLiteralValue541 b)
  | .emptyRecord => .emptyRecord
  | .exactEmpty => .exactEmpty
  | .required n a => .required n (quoteLiteralValue541 a)
  | .recordDefault n a b => .recordDefault n (quoteLiteralValue541 a) (quoteLiteralValue541 b)
  | .record n a b => .record n (quoteLiteralValue541 a) (quoteLiteralValue541 b)
  | .variant n a => .variant n (quoteLiteralValue541 a)
  | .arrow a ea b eb =>
      .arrow (quoteLiteralValue541 a) (quoteLiteralEffect541 ea)
        (quoteLiteralValue541 b) (quoteLiteralEffect541 eb)

def unquoteLiteralValue541 : LiteralValueSyntax541 → TyTerm Nat
  | .var n => .var n
  | .base b => .base b
  | .bottom => .bottom
  | .top => .top
  | .union a b => .union (unquoteLiteralValue541 a) (unquoteLiteralValue541 b)
  | .inter a b => .inter (unquoteLiteralValue541 a) (unquoteLiteralValue541 b)
  | .pair a b => .pair (unquoteLiteralValue541 a) (unquoteLiteralValue541 b)
  | .emptyRecord => .emptyRecord
  | .exactEmpty => .exactEmpty
  | .required n a => .required n (unquoteLiteralValue541 a)
  | .recordDefault n a b => .recordDefault n (unquoteLiteralValue541 a) (unquoteLiteralValue541 b)
  | .record n a b => .record n (unquoteLiteralValue541 a) (unquoteLiteralValue541 b)
  | .variant n a => .variant n (unquoteLiteralValue541 a)
  | .arrow a ea b eb =>
      .arrow (unquoteLiteralValue541 a) (unquoteLiteralEffect541 ea)
        (unquoteLiteralValue541 b) (unquoteLiteralEffect541 eb)

theorem literal_value_parser_round_trip_preserves_all_written_type_terms541
    (t : TyTerm Nat) : unquoteLiteralValue541 (quoteLiteralValue541 t) = t := by
  induction t <;> simp_all [quoteLiteralValue541,unquoteLiteralValue541,
    reading_and_unreading_raw_value_effect_syntax_preserves_every_constructor541]

def sameWrittenValue541 (a b : TyTerm Nat) : Bool :=
  decide (quoteLiteralValue541 a = quoteLiteralValue541 b)

theorem same_written_value_checks_literal_source_identity_not_semantic_inclusion541
    (a b : TyTerm Nat) : sameWrittenValue541 a b = true ↔ a = b := by
  constructor
  · intro h
    have quoted : quoteLiteralValue541 a = quoteLiteralValue541 b := of_decide_eq_true h
    have read := congrArg unquoteLiteralValue541 quoted
    simpa only [literal_value_parser_round_trip_preserves_all_written_type_terms541] using read
  · rintro rfl
    simp [sameWrittenValue541]

end Yulang.G21OriginalKind535
