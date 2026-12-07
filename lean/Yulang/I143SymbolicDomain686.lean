import Yulang.I143SymbolicShell686

namespace Yulang.I143.C686.SymbolicDomain
open Common (Row rowLe rowEmpty)
open CommonFinite (ProducerLeAt)
open C681.Rectangles (T branches)
open C681.ArgumentProjection (branchMeet)
open C681.RankPackets (outputs branchUnion low high)
open C685.RowSeparator (inner inner_obs)
open C685.FreshArrow (output)
open C685.DeliverDecision (bottomLike)
open RootExtrema (hasRoot)

def arguments (D : T) : Bool := (branches D).all (fun C => bottomLike (branchMeet C))
def results (D : T) : Bool := (outputs D).all (fun C => !hasRoot (branchUnion C))

def shapeChecks (D : T) (d r : Nat) : Bool :=
  (if r = 0 then true else arguments D) &&
    (if d = 0 then true else results D)

theorem arguments_exact (D : T) (r : Nat) :
    low r .bottom D ↔ arguments D = true := by
  unfold low arguments
  constructor
  · intro h
    exact List.all_eq_true.mpr (fun C c => (RootExtrema.bottom_exact (branchMeet C) r).mp (h C c))
  · intro h C c
    exact (RootExtrema.bottom_exact (branchMeet C) r).mpr (List.all_eq_true.mp h C c)

theorem results_exact (D : T) (r : Nat) :
    high r .top D ↔ results D = true := by
  unfold high results
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro C c
    have flag := (RootExtrema.top_exact (branchUnion C) r).mp (h C c)
    simp [flag]
  · intro h C c
    apply (RootExtrema.top_exact (branchUnion C) r).mpr
    have flag := List.all_eq_true.mp h C c
    simpa using flag

theorem high_result (D : T) (d r : Nat) :
    high r (output d) D ↔ (if d = 0 then true else results D) = true := by
  cases d with
  | zero =>
    simp only [output,ite_true]
    constructor
    · intro _
      trivial
    · intro _ C c
      exact (CommonFinite.producerLeAt_iff_probe _ _ _).mpr (fun e o h => CommonFinite.probeAt_bottom _ _)
  | succ d =>
    simp only [output,Nat.succ_ne_zero,ite_false]
    exact results_exact D r

theorem exact (D : T) (R : Row) (d r : Nat) :
    ProducerLeAt rowLe r (Common.observeTy d (inner R)) D ↔
      SymbolicShell.Requirements D rowEmpty R ∧ shapeChecks D d r = true := by
  rw [inner_obs]
  unfold shapeChecks
  cases r with
  | zero =>
    rw [C681.UnboundedBundles.source_zero,SymbolicShell.exact,high_result]
    simp
  | succ r =>
    rw [C681.RankPackets.source_arrow,SymbolicShell.exact,arguments_exact,high_result]
    simp

theorem rank_positive (D : T) (R : Row) (d r : Nat) :
    ProducerLeAt rowLe (r+1) (Common.observeTy d (inner R)) D ↔
      ProducerLeAt rowLe 1 (Common.observeTy d (inner R)) D := by
  rw [exact,exact]
  simp [shapeChecks]

end Yulang.I143.C686.SymbolicDomain
