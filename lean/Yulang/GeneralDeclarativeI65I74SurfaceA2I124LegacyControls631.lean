import Yulang.GeneralDeclarativeI65I74SurfaceA2I124Run631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

def legacyView (w : I124.NewWire) : Wire :=
  ⟨w.release,w.argumentRead,w.freshGraph,w.decisionInput.candidates,
    w.metadata,w.decisionInput.returns,w.blocked⟩

def replay631Compat (f : Source) (q : Nat) : Option (Report × Wire) := do
  let (c,w) ← I124.run f q
  let outcome ← match c.outcome with
    | .kept n => some (.kept n : I121.Outcome)
    | .rejectedK2 => some .rejectedK2
    | .ambiguous => none
  some (⟨c.producer,c.consumer,c.root,outcome⟩,legacyView w)

def check631Compat (bytes : ByteArray) (q : Nat) (c : Report) (w : Wire) : Bool :=
  ((decode bytes >>= fun f => I124.run f q).map fun (c',b) =>
    let outcome := match c.outcome with
      | .kept k => I124.Result.kept k
      | .rejectedK2 => I124.Result.rejectedK2
    let advertised : I124.NewReport := ⟨c.producer,c.consumer,c.root,outcome⟩
    let wire : I124.NewWire := ⟨w.release,w.argumentRead,w.freshGraph,
      {b.decisionInput with candidates := w.candidates,returns := w.returns},w.inspections,w.blocked⟩
    c' == advertised && I124.check bytes q advertised wire).getD false

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
