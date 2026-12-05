import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Models653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

/-- The row position reads an application of this nominal with a fresh
row binder. No actual row assignment or model witness is required to visit
the ordinary position, and no row position can force constructor traversal. -/
def OriginalHeadAt (arg : ArgumentRead) (h : HeadRead) : Prop :=
  h.head.nominal = arg.nominal ∧ FreshHead h

def FirstPlaceVisit (arg : ArgumentRead) (h : HeadRead) (v : Shape) (r : Test) : Prop :=
  OriginalHeadAt arg h ∧ WrittenVisit h.head.first v r

theorem written_first_visit_exact (arg : ArgumentRead) (h : HeadRead) (v : Shape) (r : Test) :
    FirstPlaceVisit arg h v r ↔ OriginalHeadAt arg h ∧ visit h.head.first v = r := by
  constructor
  · rintro ⟨written,old⟩
    exact ⟨written,written_visit_exact old⟩
  · rintro ⟨written,rfl⟩
    exact ⟨written,executable_visit_written _ _⟩

def projectedVisitPorts (a b : HeadSite) (left right : InputSite) : List VisitReceipt :=
  [comparePosition a left,comparePosition b right]

/-- At this specific role seat (after matching the source coordinates),
the synthetic second port discharges only the shape test. This theorem
does not assert that it carries the original row assignment or that
all projected seats have an original row header. -/
theorem exact_single_seat_ordinary_visit (arg : ArgumentRead) (h : HeadRead)
    (a b : HeadSite) (left right : InputSite)
    (written : OriginalHeadAt arg h)
    (first : a.pattern = h.head.first)
    (second : b.pattern = .nominal probeMarker)
    (shape : right.shape = .nominal probeMarker) :
    (eligible (projectedVisitPorts a b left right) = true ↔
      ∃ r, FirstPlaceVisit arg h left.shape r ∧ r ≠ .miss) ∧
    (∀ path node,
      (comparePosition a left ∈ positionalReturns (projectedVisitPorts a b left right) ∧
        (comparePosition a left).test = .reaches path node) ↔
      FirstPlaceVisit arg h left.shape (.reaches path node)) ∧
    (comparePosition b right).test = .captureOrMatch := by
  have sec : (comparePosition b right).test = .captureOrMatch := by
    simp [comparePosition,second,shape,visit]
  have amiss : (comparePosition a left).missed = decide (visit h.head.first left.shape = .miss) := by
    simp only [VisitReceipt.missed,comparePosition,first]
    cases visit h.head.first left.shape <;> rfl
  have bmiss : (comparePosition b right).missed = false := by simp [VisitReceipt.missed,sec]
  have elig : eligible (projectedVisitPorts a b left right) = true ↔
      visit h.head.first left.shape ≠ .miss := by
    simp [eligible,projectedVisitPorts,amiss,bmiss]
  refine ⟨?_,?_,sec⟩
  · rw [elig]
    constructor
    · intro notMiss
      exact ⟨_,(written_first_visit_exact _ _ _ _).mpr ⟨written,rfl⟩,notMiss⟩
    · rintro ⟨r,writtenR,notMiss⟩
      rwa [(written_first_visit_exact _ _ _ _).mp writtenR |>.2]
  · intro path node
    rw [written_first_visit_exact]
    constructor
    · rintro ⟨_,eq⟩
      exact ⟨written,by simpa [comparePosition,first] using eq⟩
    · rintro ⟨_,vis⟩
      have active : eligible (projectedVisitPorts a b left right) = true := by
        apply elig.mpr
        rw [vis]
        intro bad
        cases bad
      have term : (comparePosition a left).test = .reaches path node := by
        simpa [comparePosition,first] using vis
      refine ⟨?_,term⟩
      simp only [positionalReturns,active,ite_true]
      simp [projectedVisitPorts,VisitReceipt.returning,term]

/-- No return may be attributed to the second port of a cross-read seat,
even if a display byte span or a graph node number happens to coincide. -/
theorem surrogate_port_no_return (a b : HeadSite) (left right : InputSite)
    (head : b.pattern = .nominal probeMarker)
    (shape : right.shape = .nominal probeMarker) :
    comparePosition b right ∉ positionalReturns (projectedVisitPorts a b left right) := by
  have sec : (comparePosition b right).returning = false := by
    simp [VisitReceipt.returning,comparePosition,head,shape,visit]
  unfold positionalReturns
  split
  · intro h
    have yes := (List.mem_filter.mp h).2
    rw [sec] at yes
    contradiction
  · simp

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
