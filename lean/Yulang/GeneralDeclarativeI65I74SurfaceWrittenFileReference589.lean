import Yulang.GeneralDeclarativeI65I74SurfaceWrittenChild589

/-! The reference acceptance condition mentions no FullProblem, Packet,
TypedPrefix, staging function, lowering, certificate maker or Bool gate.
Only source declarations, source equations, a positive election and the
matching finite report and wire appear in it. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open RetainedFull445 (FullProblem)
open InputCoordinates475 (registryAt rawAt)
open Runner588

def WrittenFiniteWire (f : File) (q : Nat) (c : Call) (s : Election)
    (d : Impl) (name : String) (w : SurfaceWire) : Prop :=
  w.receiverRowOrdinal = 0 ∧ w.rawAddresses = List.range (Raw576.equations f q c).length ∧
  w.steps = [] ∧ w.rootOrdinal = s.rootOrdinal ∧ d.roleName = name ∧
  w.rootMarks.map Prod.fst = WrittenOrdinals f name ∧ WrittenChildCoordinates f d s w

def WrittenFileReference (f : File) (q : Nat) (r : SelectedReport) (w : SurfaceWire) : Prop :=
  SyntaxScope f ∧ ∃ c s id name body, CallAt f q c ∧ RootRole f c id name ∧
    LookupImpl f s.rootOrdinal r.rootBody.sourceDecl body ∧
    ExactSelectedReport f c s r.dictionary r ∧ ReadsMarks f c s w ∧
    WrittenFiniteWire f q c s body name w

theorem written_wire_and_exact_physical_readback_agree
    {f : File} {q : Nat} {c : Call} {s : Election} {id : Nat} {name : String} {d : Impl}
    {p : FullProblem} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (rt : RootRole f c id name)
    (ctx : SourceContext f q c p) (raw : (rawAt p).equations = Raw576.equations f q c)
    (lookup : LookupImpl f s.rootOrdinal r.rootBody.sourceDecl d)
    (report : ExactSelectedReport f c s r.dictionary r) :
    (ReadsProblem p q r w ∧ w.rawAddresses = List.range (Raw576.equations f q c).length ∧ w.steps = []) ↔
      WrittenFiniteWire f q c s d name w := by
  obtain ⟨⟨root,rootName,actual,roleAtRoot⟩,_,_,_,_,whole,_,_,_⟩ := ctx
  have sameRoot : root = id := congrArg Prod.fst (List.cons.inj (actual.symm.trans rt)).1
  subst root
  have vc : VisibleOrdinals p p.root.demand.role = WrittenOrdinals f name := by
    rw [roleAtRoot]
    exact complete_visible_ordinals_equal_the_ordered_written_roster sc
      (root_role_has_a_written_declaration rt) whole
  obtain ⟨_,_,rootOrdinal,_⟩ := report.2.2.2.2.2.1
  obtain ⟨row,atRow,rowSpec⟩ := whole.2 _ _ _ lookup
  have rowRole : row.role = p.root.demand.role ↔ d.roleName = name := by
    rw [roleAtRoot]
    exact physical_role_test_is_written_role_name_test sc (root_role_has_a_written_declaration rt) rowSpec
  have child := physical_child_coordinates_iff_original_written_where (w := w) sc whole report lookup rowSpec
  constructor
  · rintro ⟨reads,ls,empty⟩
    obtain ⟨rec,_,rk,selected,selAt,_,rRole,origin,kid⟩ := reads
    have realRoot := origin.trans rootOrdinal
    rw [realRoot] at selAt
    have sq := Option.some.inj (selAt.symm.trans atRow)
    subst selected
    rw [raw] at rec
    exact ⟨(reference_input_has_unique_receiver_row f q c _).mp rec,
      ls,empty,realRoot,rowRole.mp rRole,rk.trans vc,child.mp kid⟩
  · rintro ⟨rec,ls,empty,ord,rRole,rk,kid⟩
    refine ⟨⟨?_,?_,rk.trans vc.symm,row,ord.symm ▸ atRow,rowSpec.1,rowRole.mpr rRole,
      ord.trans rootOrdinal.symm,child.mpr kid⟩,ls,empty⟩
    · rw [raw]
      exact (reference_input_has_unique_receiver_row f q c _).mpr rec
    · intro k hk
      rw [raw]
      exact List.mem_range.mp (ls ▸ hk)

theorem original_file_gate_iff_written_file_reference
    (f : File) (q : Nat) (r : SelectedReport) (w : SurfaceWire) :
    checkOriginalFile588 f q (.source r) (.source w) = true ↔ WrittenFileReference f q r w := by
  rw [original_file_acceptance_iff_authored_reference]
  constructor
  · rintro ⟨sc,c,p,s,ca,ctx,raw,reads,report,marks,addr,steps⟩
    obtain ⟨id,name,rt,_⟩ := ctx.1
    obtain ⟨d,loc,_,_⟩ := report.2.2.2.2.2.1
    have exactWire := (written_wire_and_exact_physical_readback_agree sc rt ctx raw loc report).mp
      ⟨reads,addr,steps⟩
    exact ⟨sc,c,s,id,name,d,ca,rt,loc,report,marks,exactWire⟩
  · rintro ⟨sc,c,s,id,name,d,ca,rt,loc,report,marks,exactWire⟩
    obtain ⟨p,lp⟩ := (common_lowering_has_packet_iff_unique_written_method sc ca).mpr ⟨id,name,rt⟩
    obtain ⟨_,same⟩ := common_lowered_packet_has_original_root_and_context sc ca lp
    have raw := literal_lower_keeps_raw_equations_in_exact_order sc ca lp
    exact ⟨sc,c,p.problem,s,ca,same.2.2,raw,
      (written_wire_and_exact_physical_readback_agree sc rt same.2.2 raw loc report).mpr exactWire |>.1,
      report,marks,exactWire.2.1,exactWire.2.2.1⟩

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
