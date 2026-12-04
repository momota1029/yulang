import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Complete629

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open SurfaceA1Goal570 (returned)

theorem accepted_source_has_both_principal_k2_readings (bytes : ByteArray) (q : Nat)
    (c : Report) (w : Wire) (h : checkOriginal bytes q c w = true) :
    ∃ f, Canonical bytes q f ∧ ∀ n, PerModelReturn f n ↔ CommonReturn f n := by
  obtain ⟨f,x,legal,_,exactW⟩ := scoped_projection_recursive_release_reverse bytes q c w h
  have ⟨_,_,_,_,round⟩ := exactW.2.1
  exact ⟨f,legal,fun n =>
    k2_readings_agree_on_the_composed_fresh_principal_fragment f n w.argumentRead round⟩

theorem exact_receipt_never_returns_through_an_output_generator
    {f : Source} {x : SourceEvidence} {w : Wire} (h : ExactWire f x w)
    (i : Nat) (ret : I121.Return) (mem : ret ∈ w.returns)
    (edge : I121.Edge) (edgeMem : edge ∈ ret.path) :
    edge.src ≠ gen f.size i ∧ edge.target ≠ gen f.size i := by
  obtain ⟨_,_,_,_,_,eq,_⟩ := h
  rw [eq] at mem
  obtain ⟨point,_,atp⟩ := List.mem_filterMap.mp mem
  cases atPlace : point.place with
  | root => simp [I121.writtenReturn,atPlace] at atp
  | child k =>
    simp only [I121.writtenReturn,atPlace,Option.some.injEq] at atp
    subst ret
    have he : edge = I121.returnEdge (recView f) := List.mem_singleton.mp edgeMem
    subst edge
    simp [I121.returnEdge,recView,gen,Source.recRow,Source.size,I121.Document.recRow,returned]
    omega

theorem a_forged_generated_return_is_never_accepted
    {bytes : ByteArray} {q : Nat} {c : Report} {w : Wire} {f : Source}
    (h : decode bytes = some f) (i : Nat)
    (forge : ∃ r ∈ w.returns, ∃ a ∈ r.path, a.src = gen f.size i ∨ a.target = gen f.size i) :
    checkOriginal bytes q c w = false := by
  cases hyes : checkOriginal bytes q c w with
  | false => rfl
  | true =>
    obtain ⟨g,x,lex,_,wire⟩ := scoped_projection_recursive_release_reverse bytes q c w hyes
    have eq : g = f := Option.some.inj ((canonical_bytes_decode lex).symm.trans h)
    subst g
    obtain ⟨r,m,e,em,eq⟩ := forge
    have no := exact_receipt_never_returns_through_an_output_generator wire i r m e em
    exact False.elim (eq.elim no.1 no.2)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
