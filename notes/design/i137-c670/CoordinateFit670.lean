import SelectedEnvironment670

namespace Dots.I137.C670
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C669

def sourceCoordinates (a : Admitted) : List Nat :=
  let p := a.spelling.physical
  let s := p.proposal.spans
  [p.window.lo,p.window.hi,s.receiver.lo,s.receiver.hi,s.field.lo,s.field.hi,s.argument.lo,s.argument.hi]

theorem all_emitted_source_coordinates_fit_inside_actual_payload
    (port : FrontEnd Product) (product : Product) (path : String)
    (raw : Bytes) (site : LexicalSite) (a : Admitted)
    (written : ProductWritten port product path raw site a) :
    ∀ j ∈ sourceCoordinates a, j < raw.length := by
  obtain ⟨_,_,_,rawShape,t,obs,spans⟩ := written
  obtain ⟨_,_,pre,body,sh,holds⟩ := obs
  obtain ⟨_,_,_,_,_,_,form,_⟩ := holds
  obtain ⟨_,_,_,_,_,_,_,inside⟩ := form
  have whereDefined := (TerminalWindow.window_has_exact_raw_line raw pre.length (pre.length+body.length)).mpr
    ⟨pre,body,sh,rfl,rfl⟩
  have pair := Option.some.inj (rawShape.1.2.1.symm.trans whereDefined)
  obtain ⟨start,stop⟩ := Prod.mk.inj pair
  have len : raw.length = pre.length+body.length+1 := by
    simp [sh.1,List.length_append,Nat.add_assoc]
  rcases inside with ⟨i₁,i₂,i₃,i₄,i₅,i₆,i₇⟩
  intro j h
  simp only [sourceCoordinates,spans,view,physical,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only at i₁ i₇ <;> omega

theorem selected_native_raw_child_and_node_increment_are_lossless_if_bounded
    (port : FrontEnd Product) (product : Product) (path : String)
    (raw : Bytes) (site : LexicalSite) (a : Admitted)
    (written : ProductWritten port product path raw site a)
    (rootFits : (port.roots product).length < Coordinate.u32Modulus) :
    Coordinate.checkedChild a.rawChild = some a.rawChild ∧
      Coordinate.reserveOrdinal a.rootOrdinal = some (a.rootOrdinal+1) := by
  have c := written.2.2.1
  obtain ⟨mark,_,rank⟩ := c
  have hits := RootOrdinal.marked_has_rank _ _ mark
  rw [← rank] at hits
  have size : (((port.roots product).map HeldRoot.mark).map RootOrdinal.isNode).length <
      Coordinate.u32Modulus := by simpa using rootFits
  exact (RootOrdinal.bounded_root_gives_both_coordinates _ _ _ size hits).symm

theorem admitted_call_coordinates_lossless_if_source_is_native_sized
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery)
    (a : Admitted) (accepted : admitOriginal port files q = some a)
    (maxInput : ∀ f ∈ files, f.bytes.length < Coordinate.u32Modulus) :
    (sourceCoordinates a).map Coordinate.castAncestor = sourceCoordinates a := by
  obtain ⟨_,raw,p,unique,_,w⟩ := (admit_original_exact _ _ _ _).mp accepted
  have mem : (⟨q.file,raw⟩ : OriginalPayload) ∈ matching files q.file := by
    rw [unique]
    simp
  have m := (List.mem_filter.mp mem).1
  have h := maxInput _ m
  apply Coordinate.ancestor_path_exact
  intro j r
  exact Nat.lt_trans (all_emitted_source_coordinates_fit_inside_actual_payload _ _ _ _ _ _ w j r) h

/-- Selected child / byte budgets do not bound the count of projected
structural recovery records; exhaustion must remain a separate failure. -/
theorem record_budget_can_fail_for_an_in_bounds_ancestor_and_child :
    Coordinate.InBounds [0,1] ∧ Coordinate.checkedChild 2 = some 2 ∧
      Coordinate.emitCoordinate (Coordinate.u32Modulus-1) [0,1] 2 = none := by
  constructor
  · intro n present
    simp at present
    rcases present with rfl|rfl <;> decide
  · decide

#print axioms all_emitted_source_coordinates_fit_inside_actual_payload
#print axioms selected_native_raw_child_and_node_increment_are_lossless_if_bounded
#print axioms admitted_call_coordinates_lossless_if_source_is_native_sized
#print axioms record_budget_can_fail_for_an_in_bounds_ancestor_and_child
end Dots.I137.C670
