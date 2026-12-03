import Yulang.GeneralDeclarativeI65I74SurfaceA2S5FieldPorts603

/-! A small sanity check on the exact syntax of the already-stamped
aliased template. Two syntactic copies of a record from padding do
not make two physically written fields or two observed paths. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open S4
open SurfaceA1Goal570 (returned itemType)
open CommonNominalFullCarrier (Ty)

inductive SumSide where
  | left
  | right
  deriving DecidableEq

/-- Read a union-coordinate path without entering lower type arguments
or interpreting a field. This is only a syntactic check. -/
def readPaddingPath : Kernel.NLayer → List SumSide → Option Kernel.NLayer
  | t,[] => some t
  | .union a _,.left::rest => readPaddingPath a rest
  | .union _ b,.right::rest => readPaddingPath b rest
  | _,_ => none

theorem aliased_entry_has_two_syntactic_copies_of_the_same_return_port
    (i q l : Nat) (p : Ty) :
    let layout := FieldLayout.aliased i q
    let source := (layout.body l p)[layout.entry]?
    (source.bind fun t => readPaddingPath t [.left,.left]) =
      some (.record l (.inl 0) .emptyRecord) ∧
    (source.bind fun t => readPaddingPath t [.left,.right,.left]) =
      some (.record l (.inl 0) .emptyRecord) ∧
    layout.ports[0]? = some (returned i) ∧
    layout.ports[layout.entry]? = some (itemType q) :=
  ⟨rfl,rfl,rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
