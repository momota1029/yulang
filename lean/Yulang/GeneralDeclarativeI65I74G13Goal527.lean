import Yulang.GeneralDeclarativeI65I74G13CenterData527
import Yulang.GeneralDeclarativeI65I74G12ExactElectedFrame526
import Yulang.GeneralDeclarativeI65I72RepeatedChoice403

namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527

open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (Equation Models)
open GeneralDeclarativeEntailment320 (appendFacts)
open CommonNominalFullCarrier (Equivalent)
open RetainedFull445 (FullProblem)

def CenterReceipt527.equation (r : CenterReceipt527) : Equation :=
  ⟨r.laterCenter,.variable r.firstCenter⟩

def AgreementAtEverySameNamedSource527 (q : Request) {d : Declaration} (row : RepeatedRow403 q d)
    (m : Model) : Prop :=
  ∀ n a, (n,a) ∈ selectedInputSpans403 q row →
    Equivalent (m.assignment a.center).1 (m.assignment (selectedInput403 q row n).center).1

def FitsWithCenterTape527 (p : FullProblem) (rs : List CenterReceipt527) (m : Model) : Prop :=
  FitsFull p.state m ∧ Models (appendFacts p.old.state.core.current.ordinary (rs.map CenterReceipt527.equation))
    m.assignment

/-- Finite G13 for an actual equal-arity variable head in the already
elected original G10 frame. No post-choice center receipt is an input to
the preflight or to the election. Old model fit is kept as a conjunct. -/
def G13Goal : Prop :=
  SourceSupport502.SourceSupply522 →
  ∀ (p : FullProblem) (ledger : SourceSupport502.SourceLedger502 p)
    (read : MergedAmbiguity522.G09OriginalReader522 ledger)
    (gate : Option CandidateTape485.PreElection485)
    (chosen : OriginalElection524.Seat524)
    (f : OriginalDefault526.SelectedOutputFrame526 read chosen)
    (_ : OriginalElection524.ExactG10Winner524 read gate chosen)
    (row : RepeatedRow403 p.old.root f.frame.decl),
    ∃ (reported : List CenterReceipt527) (check : List CenterReceipt527 → Bool),
      ExactCenterTape527 Capture.center row.binders p.old.root.demand.arguments reported ∧
      (∀ rs, check rs = true ↔ ExactCenterTape527 Capture.center row.binders p.old.root.demand.arguments rs) ∧
      (∀ m, FitsWithCenterTape527 p reported m ↔
        FitsFull p.state m ∧ AgreementAtEverySameNamedSource527 p.old.root row m)

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527
