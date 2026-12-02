import Yulang.GeneralDeclarativeI65I74SurfaceReferenceRegistry589

/-! A completely reference-side criterion. The quantified model of
the authored problem is logical, not a caller-supplied runtime Packet.
Its nongermane fields are not equated to the output of lowering. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open RetainedFull445 (FullProblem)
open InputCoordinates475 (registryAt rawAt)
open Runner588

theorem independent_read_problem_transport
    {p p' : FullProblem} {q : Nat} {r : SelectedReport} {w : SurfaceWire}
    (sameEquations : (rawAt p).equations = (rawAt p').equations)
    (sameRegistry : registryAt p = registryAt p')
    (sameRole : p.root.demand.role = p'.root.demand.role) :
    ReadsProblem p q r w ↔ ReadsProblem p' q r w := by
  unfold ReadsProblem VisibleOrdinals
  rw [sameEquations,sameRegistry,sameRole]

/-- A made-up FullProblem can't change acceptance by adding a competing
declaration, reordering the raw equations or changing the root role.
Those are fixed independently by source. No maker or checker appears. -/
def AuthoredReference (f : File) (q : Nat) (r : SelectedReport) (w : SurfaceWire) : Prop :=
  SyntaxScope f ∧ ∃ c p s, CallAt f q c ∧ SourceContext f q c p ∧
    (rawAt p).equations = Raw576.equations f q c ∧ ReadsProblem p q r w ∧
    ExactSelectedReport f c s r.dictionary r ∧ ReadsMarks f c s w ∧
    w.rawAddresses = List.range (Raw576.equations f q c).length ∧ w.steps = []

theorem original_file_acceptance_iff_authored_reference
    (f : File) (q : Nat) (r : SelectedReport) (w : SurfaceWire) :
    checkOriginalFile588 f q (.source r) (.source w) = true ↔ AuthoredReference f q r w := by
  rw [file_gate_exact_without_caller_premises]
  constructor
  · rintro ⟨sc,c,actual,s,ca,lower,same,reads,report,marks,raw,steps⟩
    have equations := literal_lower_keeps_raw_equations_in_exact_order sc ca lower
    exact ⟨sc,c,actual.problem,s,ca,same.2.2,equations,reads,report,marks,equations ▸ raw,steps⟩
  · rintro ⟨sc,c,p,s,ca,context,pEquations,reads,report,marks,raw,steps⟩
    obtain ⟨role,roleName,root,_⟩ := context.1
    obtain ⟨actual,lower⟩ := (common_lowering_has_packet_iff_unique_written_method sc ca).mpr
      ⟨role,roleName,root⟩
    obtain ⟨_,same⟩ := common_lowered_packet_has_original_root_and_context sc ca lower
    have eqActual := literal_lower_keeps_raw_equations_in_exact_order sc ca lower
    have eqRaw := pEquations.trans eqActual.symm
    obtain ⟨eqRegistry,eqRole⟩ :=
      same_original_context_keeps_registry_and_root_role sc context same.2.2
    refine ⟨sc,c,actual,s,ca,lower,same,
      (independent_read_problem_transport eqRaw eqRegistry eqRole).mp reads,report,marks,?_⟩
    exact ⟨eqActual.symm ▸ raw,steps⟩

theorem any_two_authored_references_have_the_same_finite_pair
    {f : File} {q : Nat} {r r' : SelectedReport} {w w' : SurfaceWire}
    (h : AuthoredReference f q r w) (h' : AuthoredReference f q r' w') :
    r = r' ∧ w = w' := by
  obtain ⟨sc,c,p,s,ca,ctx,raw,reads,report,marks,addr,steps⟩ := h
  obtain ⟨_,c',p',s',ca',ctx',raw',reads',report',marks',addr',steps'⟩ := h'
  have eq : c = c' := Statement.invocation.inj (Option.some.inj (ca.symm.trans ca'))
  subst c'
  obtain ⟨reg,role⟩ := same_original_context_keeps_registry_and_root_role sc ctx' ctx
  have transported := (independent_read_problem_transport (raw'.trans raw.symm) reg role).mp reads'
  have zero (v : SurfaceWire) (rep : SelectedReport) (rd : ReadsProblem p q rep v) :
      v.receiverRowOrdinal = 0 := by
    have atR := rd.1
    rw [raw] at atR
    exact (reference_input_has_unique_receiver_row f q c _).mp atR
  let packet : Packet := ⟨p,f,q⟩
  have a : ExactReference f q c packet r w :=
    ⟨⟨rfl,rfl,ctx⟩,reads,⟨zero w r reads,raw.symm ▸ addr,steps⟩,s,report,marks⟩
  have b : ExactReference f q c packet r' w' :=
    ⟨⟨rfl,rfl,ctx⟩,transported,⟨zero w' r' transported,raw.symm ▸ addr',steps'⟩,s',report',marks'⟩
  exact exact_reference_pair_is_unique a b

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
