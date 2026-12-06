import SourceAnchors670
import IncrementalFlat669

namespace Dots.I134.C670
open Dots.I137.C669 Dots.I137.C667.Mask Dots.I134.C668 Dots.I134.C669 Dots.I134.C667
open Yulang.Effects Yulang.RowFlowSchemes

def addBodySpan (spans : Fin n → Option Range) (t : Fin n) (w : Range) :
    Fin n → Option Range := fun i => if i = t then some w else spans i

theorem single_authored_anchor_decoding_commutes_with_known_binding
    (raw : Bytes) (known : List ExactOperation) (spans : Fin n → Option Range)
    (fixed : Fin n → Option (Row ExactOperation)) (t : Fin n) (w : Range)
    (r : Row ExactOperation) (old : boundedAnchors raw known spans = some fixed)
    (body : oneSourceAnchor raw known (some w) = some (some r)) :
    boundedAnchors raw known (addBodySpan spans t w) = some (addAnchor fixed t r) := by
  refine (every_source_anchor_is_read_without_default _ _ _ _).mpr ?_
  intro i
  by_cases e : i = t
  · simp [addBodySpan,addAnchor,e,(one_authored_anchor_exact _ _ _ _).mp body]
  · simp [addBodySpan,addAnchor,e,(every_source_anchor_is_read_without_default _ _ _ _).mp old i]

theorem prepared_absent_body_is_exactly_unbound
    (raw : Bytes) (known : List ExactOperation) (spans : Fin n → Option Range)
    (fixed : Fin n → Option (Row ExactOperation)) (t : Fin n)
    (old : boundedAnchors raw known spans = some fixed)
    (free : spans t = none) : fixed t = none := by
  have h := (every_source_anchor_is_read_without_default _ _ _ _).mp old t
  simpa [free,OneAnchorWritten] using h

def fastSourceInsert (problem : Problem n) (palette : Row ExactOperation)
    (display : Fin n → Row DisplayedFamily) (raw : Bytes) (known : List ExactOperation)
    (fixed : Fin n → Option (Row ExactOperation)) (t : Fin n) (w : Range) : Bool :=
  match oneSourceAnchor raw known (some w) with
  | some (some fresh) =>
    validateLocalUpdate problem (finiteCeiling (flatten problem) palette fixed display) fixed display t fresh
  | _ => false

theorem fast_original_insertion_matches_late_full_rebuild_for_a_valid_new_body
    (problem : Problem n) (palette : Row ExactOperation) (display : Fin n → Row DisplayedFamily)
    (raw : Bytes) (known : List ExactOperation) (spans : Fin n → Option Range)
    (fixed : Fin n → Option (Row ExactOperation)) (t : Fin n) (w : Range)
    (fresh : Row ExactOperation) (old : boundedAnchors raw known spans = some fixed)
    (free : spans t = none)
    (validBody : oneSourceAnchor raw known (some w) = some (some fresh)) :
    fastSourceInsert problem palette display raw known fixed t w =
      authoredRowCheck problem palette display raw known (addBodySpan spans t w) := by
  have f := prepared_absent_body_is_exactly_unbound _ _ _ _ _ old free
  have new := single_authored_anchor_decoding_commutes_with_known_binding raw known spans fixed t w fresh old validBody
  simp [fastSourceInsert,authoredRowCheck,validBody,new,Option.any,
    incremental_validation_equals_full_recomputation _ _ _ _ _ _ f]

theorem fast_insertion_rejects_an_ill_formed_explicit_body
    (problem : Problem n) (palette : Row ExactOperation) (display : Fin n → Row DisplayedFamily)
    (raw : Bytes) (known : List ExactOperation) (fixed : Fin n → Option (Row ExactOperation))
    (t : Fin n) (w : Range) (bad : oneSourceAnchor raw known (some w) = none) :
    fastSourceInsert problem palette display raw known fixed t w = false := by
  simp [fastSourceInsert,bad]

#print axioms single_authored_anchor_decoding_commutes_with_known_binding
#print axioms prepared_absent_body_is_exactly_unbound
#print axioms fast_original_insertion_matches_late_full_rebuild_for_a_valid_new_body
#print axioms fast_insertion_rejects_an_ill_formed_explicit_body
end Dots.I134.C670
