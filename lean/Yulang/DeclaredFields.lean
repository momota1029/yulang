import Yulang.StoredArrows

/-! A resolved arrow field contributes a permission when the container
crosses a call boundary. The actual latent row may be smaller than the
declaration, and can already carry barriers from earlier callers. -/
namespace Yulang.UnifiedInference.QualifiedExecution.DeclaredFields

open Directed OperationalTyping
open PartialEvaluation (Val Member)
open InfiniteOperationalCorrespondence (CoreType)
open InfiniteRowHygiene (protectRow)
open RecursiveRows (SetRow)

variable {n : Nat} {Key Atom : Type} {x y : Shape}

def cross (scope : Fin n) (grant : Permission Key)
    (f : Val n Key Atom (.arrow x y)) : Val n Key Atom (.arrow x y) :=
  fun arg => (f arg).mapRequests (protect scope grant)

/-- The grant acts on requests made when invoking the field, including
every continuation. It never introduces the declared effects by itself. -/
theorem typed [DecidableEq Key] {api : OperationPackets.Interface n Key Atom}
    {u v : CoreType n Key} {input actual : SetRow n Key}
    {f : Val n Key Atom (.arrow x y)}
    (stored : Member api (.arrow u input v actual) (.arrow x y) f)
    (scope : Fin n) (grant : Permission Key) :
    Member api (.arrow u input v (protectRow scope grant actual)) (.arrow x y)
      (cross scope grant f) := by
  intro arg ok
  exact (stored arg ok).shift (.protect scope grant)

/-- No grant made by a declaration can cancel an older barrier. The
fresh coordinate is allocated even for rows with arbitrary signed weights. -/
theorem capture (handled : List Key) (grant : Permission Key) (o : Occurrence n Key) :
    Capturable handled (protect FreshBoundaries.fresh grant (FreshBoundaries.liftOccurrence o)) ↔
      Capturable handled o ∧ grant o.key = true :=
  FreshBoundaries.fresh_protect_capture_iff handled grant o

theorem two_crossings (handled : List Key) (prior grant : Permission Key) (o : Occurrence n Key) :
    Capturable handled (protect FreshBoundaries.fresh grant (FreshBoundaries.liftOccurrence
      (protect FreshBoundaries.fresh prior (FreshBoundaries.liftOccurrence o)))) ↔
      Capturable handled o ∧ prior o.key = true ∧ grant o.key = true := by
  rw [capture, capture, and_assoc]
  rfl

end Yulang.UnifiedInference.QualifiedExecution.DeclaredFields
