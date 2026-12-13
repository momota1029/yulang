import Fresh.UnionConsumerMask

/-! The shared projection scan specialized to the runtime masks. -/
namespace Fresh.Interval.UnionFlow.Returns.Consumer

abbrev Report := Projection.Report Bits
abbrev Cell.budget := @Projection.Cell.budget Bits Bits
def Below (xs : Args) (cs : List Cell) (r : Row) :=
  ∀ c ∈ cs, storage.Accepts c (argument xs) r
def instantiate (xs : Args) (cs : List Cell) := storage.instantiate (argument xs) cs

theorem scan_bound (xs : Args) (cs : List Cell) (out : Masks) :
    let run := storage.scan (argument xs) out cs
    run.visits ≤ cs.length ∧ run.probes ≤ (cs.map Cell.budget).sum :=
  storage.scan_bound (argument xs) cs out

theorem principal (xs cs r) :
    (∃ t, (instantiate xs cs).masks = some t ∧ Contains t r) ↔ Below xs cs r :=
  storage.principal (argument xs) cs r

end Fresh.Interval.UnionFlow.Returns.Consumer
