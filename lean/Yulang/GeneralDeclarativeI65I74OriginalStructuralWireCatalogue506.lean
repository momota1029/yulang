import Yulang.GeneralDeclarativeI65I74OrdinaryStructuralPlacement506

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralNominalCenteredHeadMatExpressions (Expr)

mutual
/-- The tree of the old translated expression bounds structural proof
discovery. Each node uses only rows at the actual physical name there. -/
def originalStructuralWireCatalogue506 (s : GeneralDeclarativeHead320.State)
    (name : Nat) : Expr → List G06ReadWire499
  | .variable _ => captureWireAlternatives506 s name
  | .variant tag code =>
    (structuralPhysicalPlacements506 s name (structuralUnaryChild506 tag)).flatMap fun (row,n) =>
      (originalStructuralWireCatalogue506 s n code).map (.unary row n)
  | .record label a b =>
    (structuralPhysicalPlacements506 s name (structuralBinaryChildren506 (some label))).flatMap
      fun (row,l,r) =>
        (originalStructuralWireCatalogue506 s l a).flatMap fun x =>
          (originalStructuralWireCatalogue506 s r b).map (.binary row l r x)
  | .join a b =>
    (structuralPhysicalPlacements506 s name (structuralBinaryChildren506 none)).flatMap
      fun (row,l,r) =>
        (originalStructuralWireCatalogue506 s l a).flatMap fun x =>
          (originalStructuralWireCatalogue506 s r b).map (.binary row l r x)
  | .primitive k es =>
    (structuralPhysicalPlacements506 s name (structuralApplicationChildren506 (.primitive k es))).flatMap
      fun (row,ns) => (originalStructuralForestCatalogue506 s es ns).map (.app row)
  | .nominal k es =>
    (structuralPhysicalPlacements506 s name (structuralApplicationChildren506 (.nominal k es))).flatMap
      fun (row,ns) => (originalStructuralForestCatalogue506 s es ns).map (.app row)
termination_by code => sizeOf code

def originalStructuralForestCatalogue506 (s : GeneralDeclarativeHead320.State) :
    List Expr → List Nat → List G06ReadForest499
  | [],[] => [.nil]
  | e::es,n::ns =>
    (originalStructuralWireCatalogue506 s n e).flatMap fun head =>
      (originalStructuralForestCatalogue506 s es ns).map (.cons n head)
  | _,_ => []
termination_by codes _ => sizeOf codes
end

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
