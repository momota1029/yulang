import Yulang.GeneralDeclarativeI65I74G10PlainWireInventory524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open WholeMerge517
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeHead320 (Equation)

def wireAsWholeWitness524 (w : WholeTagRowWire517) : LocalPlainWholeWitness517 :=
  ⟨w.origin,w.lower,w.center,w.upper,w.writtenJoin⟩

def plainPacketFromPhysical524 {s : I72.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s.core q) (rows : List Equation)
    (tag : Nat) (tree : PlainTagTree517) (wire : WholeTagRowWire517) : Option PlainArgumentPacket518 := do
  let a ← readPhysicalTaggedWhole517 s q wire tag
  let report : LocalPlainWholeReport517 :=
    ⟨tag,wire.argument,f.ordinal,a.source.issuer,writtenCopies517 tree a.payload⟩
  let witness := wireAsWholeWitness524 wire
  let _ ← attachPlainLocalAtFrame518 f rows report witness
  pure (report,witness)

theorem read_back_computed_plain_packet_has_its_exact_frame_argument_and_authority524
    {s : I72.State} {q : I72.Request} (f : AuthoredBodyFrame393 s.core q) (rows : List Equation)
    (tag : Nat) (tree : PlainTagTree517) (wire : WholeTagRowWire517) (packet : PlainArgumentPacket518)
    (seen : plainPacketFromPhysical524 f rows tag tree wire = some packet) :
    packet.1.argument = wire.argument ∧ Nonempty (PlainLocalAtFrame518 f rows packet.1 packet.2) := by
  obtain ⟨p,_,rest⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨a,_,printed⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj printed
  exact ⟨rfl,⟨a⟩⟩

def synthesizePlainArgument524 {s : I72.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s.core q) (rows : List Equation) (i : Nat) :
    Option PlainArgumentPacket518 := do
  let arg ← q.demand.arguments[i]?
  let written ← f.decl.head[i]?
  let tag ← firstWrittenPlainTag524 written
  let tree ← readPlainTagTree517 tag written
  (physicalPlainWireInventory524 s i arg tag).findSome? (plainPacketFromPhysical524 f rows tag tree)

theorem a_computed_plain_argument_reads_only_its_original_typed_frame_and_rows524
    {s : I72.State} {q : I72.Request} (f : AuthoredBodyFrame393 s.core q) (rows : List Equation)
    (i : Nat) (packet : PlainArgumentPacket518) (yes : synthesizePlainArgument524 f rows i = some packet) :
    packet.1.argument = i ∧ Nonempty (PlainLocalAtFrame518 f rows packet.1 packet.2) := by
  obtain ⟨arg,_,rest⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨written,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨tag,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨tree,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨wire,origin,found⟩ := List.exists_of_findSome?_eq_some rest
  have h := read_back_computed_plain_packet_has_its_exact_frame_argument_and_authority524
    f rows tag tree wire packet found
  have index : wire.argument = i := by
    simp only [physicalPlainWireInventory524,List.mem_flatMap,List.mem_map,List.mem_range] at origin
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := origin
    rfl
  exact ⟨h.1.trans index,h.2⟩

theorem every_independent_supported_plain_argument_is_found_by_its_finite_source_inventory524
    {s : I72.State} {q : I72.Request} {f : AuthoredBodyFrame393 s.core q}
    {rows : List Equation} {r : LocalPlainWholeReport517} {w : LocalPlainWholeWitness517}
    (a : PlainLocalAtFrame518 f rows r w) :
    (synthesizePlainArgument524 f rows r.argument).isSome = true := by
  let physical := a.read.place
  let wire := (PlainWitnessWire517 r w).rows
  have authored : f.decl.head[r.argument]? = some (authoredPlainTagTree517 r.tag a.read.tree) := by
    have seen := a.read.actualGroup
    change a.read.declared.head[r.argument]? = some (authoredPlainTagTree517 r.tag a.read.tree) at seen
    rwa [a.declared] at seen
  have inList := each_real_physical_plain_witness_is_in_the_original_inventory524 physical
  have located : readPhysicalTaggedWhole517 s q wire r.tag = some physical :=
    replay_reads_back_the_entire_independent_literal_merge_site517 physical
  have showReport : (⟨r.tag,wire.argument,f.ordinal,physical.source.issuer,
      writtenCopies517 a.read.tree physical.payload⟩ : LocalPlainWholeReport517) = r := by
    rw [← a.ordinal, a.issuer, ← a.read.literalCaptures]
    cases r
    rfl
  have showWitness : wireAsWholeWitness524 wire = w := by cases w; rfl
  have valid : plainPacketFromPhysical524 f rows r.tag a.read.tree wire = some (r,w) := by
    have found := attached_plain_argument_roundtrips_at_its_original_body_and_all_three_slots518 a
    unfold plainPacketFromPhysical524
    simp only [located,Bind.bind,Option.bind]
    rw [showReport,showWitness,found]
    rfl
  unfold synthesizePlainArgument524
  have arg : q.demand.arguments[r.argument]? = some physical.arg := physical.atArgument
  simp only [arg,authored,the_first_authored_plain_tag_is_exact_for_every_original_plain_tree524,
    reading_a_plain_group_returns_its_original_tag_bracketing_and_all_binders517,Bind.bind,Option.bind,
    List.isSome_findSome?,List.any_eq_true]
  exact ⟨wire,inList,by simp [valid]⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
