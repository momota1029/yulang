import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Ground622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

open SurfaceA1Goal570 (receiverType itemType)

def releasedPhysicalWrites623 (f : File) (i : Nat) (d : Imp) (l r : Clause)
    (out : String) (rhs : Rhs) (lv rv ov : Nat) : List Write :=
  [⟨I118.address f.length i .first,whereSite f i d false l,lv⟩,
   ⟨I118.address f.length i .second,whereSite f i d true r,rv⟩,
   ⟨I118.address f.length i .parent,outputSite f i d out rhs,ov⟩]

theorem read_slot_distinct623 {p q : Nat} (hpq : p < q) :
    receiverType q ≠ receiverType p ∧ receiverType q ≠ itemType p := by
  unfold receiverType itemType
  omega

private theorem different_output_sites623 {n i : Nat} (hi : i < n)
    {s t : I118.SiteIndex} (hs : s ≠ t) :
    I118.address n i s ≠ I118.address n i t :=
  fun e => hs (I118.reservation_is_injective hi hi e).2

private theorem find_known_stem623 (k p item : Nat)
    (h₁ : k ≠ receiverType p) (h₂ : k ≠ itemType p) :
    known [(receiverType p,.singletonList item),(itemType p,.nominal item)] k = none := by
  simp [known,List.find?,beq_false_of_ne (Ne.symm h₁),beq_false_of_ne (Ne.symm h₂)]

private theorem after_head_find623 (f : File) (i : Nat) (d : Imp) (l r : Clause)
    (out : String) (rhs : Rhs) (lv rv ov : Nat) (hi : i < f.length) :
    readAfter (releasedPhysicalWrites623 f i d l r out rhs lv rv ov)
      (I118.address f.length i .parent) = some ov := by
  have f1 : I118.address f.length i .first ≠ I118.address f.length i .parent :=
    different_output_sites623 hi (by decide)
  have f2 : I118.address f.length i .second ≠ I118.address f.length i .parent :=
    different_output_sites623 hi (by decide)
  simp [releasedPhysicalWrites623,readAfter,List.find?,beq_false_of_ne f1,beq_false_of_ne f2]

/-- This is the post-write lookup in G03b, conditional only on the
positions and produced write values. Nothing about old K2 results is input.
The actual singleton-list edge is rebuilt from the newly solved assignment. -/
theorem post_write_ground_replay623
    (f : File) (i p q item lv rv ov : Nat) (d : Imp) (l r : Clause)
    (out : String) (rhs : Rhs) (hi : i < f.length) (hpq : p < q) (hq : q < f.length) :
    let a := I118.address f.length i .parent
    let rwrites := releasedPhysicalWrites623 f i d l r out rhs lv rv ov
    let stem : Assignment := [(receiverType p,.singletonList item),(itemType p,.nominal item)]
    let applied := stem ++ rwrites.map (fun w => (w.address,.nominal w.value))
    known stem (receiverType q) = none ∧ readAfter rwrites a = some ov ∧
    ∃ solved, solveSingleGround applied ⟨a,receiverType q,.equal⟩ = some solved ∧
      known solved (receiverType q) = some (.nominal ov) ∧
      rootEdge solved (receiverType p) (itemType p) = [(receiverType p,itemType p)] ∧
      (∀ pos, ¬ NonemptyWalk (rootEdge solved (receiverType p) (itemType p)) pos pos) ∧
      ∀ poses, groundReturns (rootEdge solved (receiverType p) (itemType p)) poses = [] := by
  dsimp only
  let a := I118.address f.length i .parent
  let w1 := I118.address f.length i .first
  let w2 := I118.address f.length i .second
  let rr := receiverType p
  let ri := itemType p
  let rd := receiverType q
  let stem : Assignment := [(rr,.singletonList item),(ri,.nominal item)]
  let applied : Assignment := stem ++ [(w1,.nominal lv),(w2,.nominal rv),(a,.nominal ov)]
  change known stem rd = none ∧
    readAfter (releasedPhysicalWrites623 f i d l r out rhs lv rv ov) a = some ov ∧ _
  obtain ⟨hqr,hqi⟩ := read_slot_distinct623 hpq
  obtain ⟨har,hai⟩ := I118.ground_input_slots_are_separate (i:=i) (by omega : p < f.length) .parent
  have hra := (I118.ground_input_slots_are_separate (i:=i) hq .parent).1
  have hr1 := (I118.ground_input_slots_are_separate (i:=i) hq .first).1
  have hr2 := (I118.ground_input_slots_are_separate (i:=i) hq .second).1
  have h1a : w1 ≠ a := different_output_sites623 hi (by decide)
  have h2a : w2 ≠ a := different_output_sites623 hi (by decide)
  have cross : rr ≠ ri := list_and_item_slots_differ p
  have hbefore : known stem rd = none := find_known_stem623 rd p item hqr hqi
  have no : known applied rd = none := by
    simp [known,applied,stem,List.find?,beq_false_of_ne (show rr ≠ rd from Ne.symm hqr),
      beq_false_of_ne (show ri ≠ rd from Ne.symm hqi),beq_false_of_ne (show w1 ≠ rd from hr1),
      beq_false_of_ne (show w2 ≠ rd from hr2),beq_false_of_ne (show a ≠ rd from hra)]
  have has : known applied a = some (.nominal ov) := by
    simp [known,applied,stem,List.find?,beq_false_of_ne (show rr ≠ a from Ne.symm har),
      beq_false_of_ne (show ri ≠ a from Ne.symm hai),beq_false_of_ne h1a,beq_false_of_ne h2a]
  let solved : Assignment := (rd,.nominal ov) :: applied
  have solve : solveSingleGround applied ⟨a,rd,.equal⟩ = some solved := by
    simp [solveSingleGround,no,has,solved]
  have hread : known solved rd = some (.nominal ov) := by simp [known,solved,List.find?]
  have edge : rootEdge solved rr ri = [(rr,ri)] := by
    have left : known solved rr = some (.singletonList item) := by
      simp [known,solved,applied,stem,List.find?,beq_false_of_ne (show rd ≠ rr from hqr)]
    have right : known solved ri = some (.nominal item) := by
      simp [known,solved,applied,stem,List.find?,beq_false_of_ne (show rd ≠ ri from hqi),beq_false_of_ne cross]
    simp [rootEdge,left,right]
  refine ⟨hbefore,after_head_find623 f i d l r out rhs lv rv ov hi,solved,solve,hread,edge,?_,?_⟩
  · rw [edge]
    exact fun pos => singleton_edge_no_return cross
  · intro poses
    rw [edge]
    unfold groundReturns
    rw [List.filterMap_eq_nil_iff]
    intro j _
    have off : (j,j) ≠ (rr,ri) := by
      intro eq
      exact cross ((congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq))
    simp [off]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
