import Yulang.GeneralDeclarativeI65I74G08FrozenGroupBody521

set_option maxHeartbeats 35000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502 SourceSupply521)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open ResidualScope508 (ReadActualEvents509)

def G08CatalogueItem522 {p : FullProblem} (s : SourceLedger502 p) (item : FrozenGroupWire521) : Prop :=
  match item with
  | (.inl r,w) => checkFinitePlain521 p s r w = true
  | (.inr r,w) => checkFiniteNominal521 p r w = true

/-- The original compiler-facing gap: one finite catalogue for this
problem and ledger, not an input supplied by the caller per report.
Coverage is only of independently supplied exact original grouped
frames and literal Where reports. Nothing elects a frame here. -/
def G08OriginalCatalogueProducer522 : Prop :=
  SourceSupply521 → ∀ (p : FullProblem) (s : SourceLedger502 p),
    ∃ catalogue : List FrozenGroupWire521,
      (∀ item ∈ catalogue, G08CatalogueItem522 s item) ∧
      ∀ (f : AuthoredBodyFrame393 p.old.state.core p.old.root) vis reports
        (b : BodyFromFrozenGroups521 s f vis reports) (children : ReadActualEvents509 p)
        (r : Checker408.Result),
        ExactPlainRootWithOriginalWhere518 children b.body r →
        ∃ wires code, wires.map Prod.fst = reports ∧
          (∀ w ∈ wires, w ∈ catalogue) ∧
          checkFrozenGroupBodyReport521 s f (b.exactFrame ▸ b.body.identified) vis wires children r code = true

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
