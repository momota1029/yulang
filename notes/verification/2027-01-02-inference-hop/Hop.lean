import Yulang.MatchedFrontier

namespace Yulang.UnifiedInference.SccProjection.Upper.MatchedFrontier

/-- A single supplier has no cap yet. Finish the whole pop at i, then
scan j immediately with the same cap and the same remaining work.
No step of the continuation has to re-read the old table. -/
theorem Run.immediate {g : Graph} {a : Array Cap} {xs rest : List Nat}
    {i j : Nat} {u : Region.Lower} {r : State}
    (ready : Schedule g xs (i :: rest)) (single : next g i = [j])
    (sent : a[i]? = some (some u)) (empty : a[j]? = some none)
    (tail : Run g (scan (some u) ⟨a.setIfInBounds j (some u), rest⟩ (next g j)) r) :
    Run g ⟨a, xs⟩ r := by
  have hj : j < a.size := by
    by_cases h : j < a.size
    · exact h
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at empty
  apply Run.step ready
  have first : pop g a i rest = ⟨a.setIfInBounds j (some u), j :: rest⟩ := by
    simp [pop, single, scan, send, State.read, sent, empty, meet, Option.or]
  rw [first]
  apply Run.step (i := j) (rest := rest) ⟨fun _ h => h, fun _ h _ => h⟩
  simpa [pop, Array.setIfInBounds, hj] using tail

#print axioms Run.immediate
#print axioms solve_eq

end Yulang.UnifiedInference.SccProjection.Upper.MatchedFrontier
