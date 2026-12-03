import Yulang.GeneralDeclarativeI65I74SurfaceA2S5LegacyFiniteFit610

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610.Legacy
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Packet609
open InputCoordinates475 (rawAt)

/-- Forget only the physical destinations, retaining the ordered
written values and all other fields of the two tapes. -/
def eraseDestinations (w : I116.FileWire) : I116.FileWire :=
  {w with core := {w.core with writePlaces := w.core.writePlaces.map fun (_,x) => (0,x)}}

theorem erasure_does_not_change_the_exact_authored_wire_condition
    {f : File} {q : Nat} {c : Call} {s : Pick} {a : After} {w : I116.FileWire} :
    I116.ExactAuthoredWire f q c s a (eraseDestinations w) ↔
      I116.ExactAuthoredWire f q c s a w := Iff.rfl

theorem erasure_keeps_the_ordered_written_outputs (w : I116.FileWire) :
    (eraseDestinations w).core.writePlaces.map Prod.snd = w.core.writePlaces.map Prod.snd := by
  simp [eraseDestinations,List.map_map,Function.comp_def]

theorem exact_authored_wires_with_the_same_ordered_writes_agree_after_erasure
    {f : File} {q : Nat} {c : Call} {s : Pick} {a : After} {w w' : I116.FileWire}
    (left : I116.ExactAuthoredWire f q c s a w) (right : I116.ExactAuthoredWire f q c s a w')
    (outputs : w.core.writePlaces.map Prod.snd = w'.core.writePlaces.map Prod.snd) :
    eraseDestinations w = eraseDestinations w' := by
  obtain ⟨i,ad,rs,ro,co,rm,cm,ev⟩ := left
  obtain ⟨i',ad',rs',ro',co',rm',cm',ev'⟩ := right
  have writePlaces := congrArg (List.map (fun x : WrittenOutput => (0,x))) outputs
  simp only [List.map_map,Function.comp_def] at writePlaces
  cases w with
  | mk core ra re =>
    cases w' with
    | mk other ra' re' =>
      cases core
      cases other
      simp only [eraseDestinations,I116.FileWire.mk.injEq,Wire.mk.injEq]
      exact ⟨⟨i.trans i'.symm,ro.trans ro'.symm,co.trans co'.symm,rm.trans rm'.symm,
        cm.trans cm'.symm,writePlaces,ev.trans ev'.symm⟩,ad.trans ad'.symm,rs.trans rs'.symm⟩

/-- Additional checks are purely finite: the write destinations are
distinct, avoid the bounded list of protected original variables, and
each written output encodes as an authored closed constructor. -/
def legacySideChecks (f : File) (q : Nat) (w : I116.FileWire) : Bool :=
  let zs := w.core.writePlaces.map Prod.fst
  decide zs.Nodup && zs.all (fun z => decide (z ∉ originalBlockedSlots f q)) &&
    (w.core.writePlaces.mapM (literalBinding f)).isSome

theorem reads_post_writes_implies_finite_legacy_checks
    {f : File} {q : Nat} {p : Packet} {a : After} {w : I116.FileWire}
    (fits : ReadsPostWrites f q p a w.core) : legacySideChecks f q w = true := by
  obtain ⟨_,diff,fresh,encoded,reads,_,_⟩ := fits
  simp only [legacySideChecks,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨diff,?_⟩,any_encoded_write_list_can_be_read_as_ordered_literal_bindings reads⟩
  intro z atZ
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp atZ
  exact not_in_original_blocked_slots_iff_legacy_fresh.mpr (fresh row mem)

theorem finite_legacy_checks_construct_a_fitted_model_for_the_claimed_write_places
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Packet} {a : After} {w : I116.FileWire}
    (auth : AuthoredFile b f) (call : CallAt f q c) (lower : lowerOriginalPacket b q = some p)
    (outputs : w.core.writePlaces.map Prod.snd = a.writes) (checks : legacySideChecks f q w = true) :
    ReadsPostWrites f q p a w.core := by
  simp only [legacySideChecks,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at checks
  obtain ⟨⟨diff,fresh⟩,encoded⟩ := checks
  obtain ⟨bindings,got⟩ := Option.isSome_iff_exists.mp encoded
  obtain ⟨sameSlots,enc⟩ := decoded_literal_bindings_preserve_exact_order_and_encode got
  have freshSrc : ∀ x ∈ w.core.writePlaces, notOldInputSlot f q x.1 := by
    intro row h
    exact not_in_original_blocked_slots_iff_legacy_fresh.mp
      (fresh row.1 (List.mem_map.mpr ⟨row,h,rfl⟩))
  have freshRows : ∀ x ∈ bindings, notOldInputSlot f q x.1 := by
    intro row mem
    have h : row.1 ∈ bindings.map Prod.fst := List.mem_map.mpr ⟨row,mem,rfl⟩
    rw [sameSlots] at h
    obtain ⟨source,atSource,eq⟩ := List.mem_map.mp h
    rw [←eq]
    exact freshSrc source atSource
  obtain ⟨prep,_,_,ex,_,_,sameRaw,_⟩ := successful_original_packet_has_the_exact_live_prewrite_context auth call lower
  obtain ⟨m,fit⟩ := every_distinct_fresh_literal_binding_list_fits_the_original_graph
    ex.prepared.scheme.prefixExact ex.prepared.fitted bindings (by rwa [sameSlots]) freshRows
  exact ⟨outputs,diff,freshSrc,_,enc,m,by rwa [sameRaw]⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610.Legacy
