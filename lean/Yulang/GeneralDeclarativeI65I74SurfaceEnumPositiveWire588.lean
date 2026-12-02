import Yulang.GeneralDeclarativeI65I74SurfaceEnumPositiveWireGoal587
import Yulang.GeneralDeclarativeI65I74SurfaceEnumStageWireFields587
import Yulang.GeneralDeclarativeI65I74SurfaceExactFiniteWireFields585

/-! Reconstruct a finite enum-positive certificate from one original File.
The checked report and wire must agree in every finite field. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586
open RecursivePrincipal582.RootRouting584 (WirePacket compareFiniteWireFields finite_wire_field_compare_iff)
open RawHandoff578 (atWrittenRoot old_source_context_after_unique_written_root)

def makeEnumPositiveWire588 (f : File) (q : Nat) : Option WirePacket := do
  if !decide (SyntaxScope f) then none else
  let t ← Emit574.emit f q
  let p ← Lower576.lower t
  let st ← Lower578.lower t
  let (root,_) ← p.call.rootRole
  let out ← routeWrittenEnum587 t
  let elected ← out.elected
  let rep ← enumBodiesAt587 p st elected
  let w ← enumWireAt587 st out elected
  pure (⟨atWrittenRoot p st root,f,q⟩,rep,w)

def checkEnumPositiveWire588 (f : File) (q : Nat) (r : SelectedReport) (w : SurfaceWire) : Bool :=
  match makeEnumPositiveWire588 f q with
  | some (_,rep,wire) => compareFiniteWireFields r rep w wire
  | none => false

theorem enum_wire_gate_exact_all_finite_fields (f : File) (q : Nat) (r : SelectedReport) (w : SurfaceWire) :
    checkEnumPositiveWire588 f q r w = true ↔ ∃ p, makeEnumPositiveWire588 f q = some (p,r,w) := by
  unfold checkEnumPositiveWire588
  cases got : makeEnumPositiveWire588 f q with
  | none => simp
  | some x =>
    obtain ⟨p,rep,wire⟩ := x
    rw [finite_wire_field_compare_iff]
    simp [eq_comm]

/-- A completed intermediate stage is not an added caller premise. This
private supply lemma proves the maker equation with all actual coordinates. -/
private theorem make_equation_of_actual_enum_route
    {f : File} {q root : Nat} {c : Call} {t : Tape} {rn : String}
    {p : TypedPrefix} {st : Stage} {out : EnumRouting} {sel : Election}
    {rep : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (rt : RootRole f c root rn) (em : Emit574.emit f q = some t)
    (lp : Lower576.lower t = some p) (ep : ExactPrefix f q c t p) (ls : Lower578.lower t = some st)
    (ran : routeWrittenEnum587 t = some out) (chosen : out.elected = some sel)
    (body : enumBodiesAt587 p st sel = some rep) (wire : enumWireAt587 st out sel = some w) :
    makeEnumPositiveWire588 f q = some (⟨atWrittenRoot p st root,f,q⟩,rep,w) := by
  have role := (ep.exactOccurrence.uniqueRootRole root rn).mpr rt
  simp [makeEnumPositiveWire588,sc,em,lp,ls,role,ran,chosen,body,wire]

private theorem selected_actual_enum_route_supplies_exact_packet
    {f : File} {q root : Nat} {c : Call} {t : Tape} {rn name tag : String}
    {out : EnumRouting} {sel : Election}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (em : Emit574.emit f q = some t) (spell : c.item.value = .variant name tag)
    (route : routeWrittenEnum587 t = some out) (chosen : out.elected = some sel) :
    ∃ packet rep wire, makeEnumPositiveWire588 f q = some (packet,rep,wire) ∧
      ExactEnumPositiveWire587 f q c root packet rep wire ∧
      ExactSelectedReport f c sel rep.dictionary rep := by
  obtain ⟨p,st,out',run,lp,ls,es,_,written,_,_,_,first,_,order,rows,selected,sourceSelect⟩ :=
    actual_written_enum_routes_exactly sc ca rt em spell
  have same := Option.some.inj (run.symm.trans route)
  subst out'
  have canon : t = Emit574.emittedTape f q := Option.some.inj em.symm
  have ht := canon.symm ▸ Emit574.executable_tape_has_every_original_field sc ca
  obtain ⟨p',_,lp',ep,_,_⟩ := Lower578.exact_lower_of_source sc ca ht
  have pEq := Option.some.inj (lp'.symm.trans lp)
  subst p'
  have wd : EnumAt f out.item.enumSource name tag ∧ SourceItem f c.item.value (.inl out.item.enumSource) := by
    simpa only [WrittenItem,spell,Operand.variant.injEq,true_and] using written
  have ind := (sourceSelect sel).mp chosen
  obtain ⟨rep,w,body,wire,report,reads,marks⟩ :=
    actual_enum_stage_produces_independent_report_and_wire sc rt ep es wd.1 wd.2 first
      order rows (selected.symm.trans chosen) ind
  let packet : Packet := ⟨atWrittenRoot p st root,f,q⟩
  have make := make_equation_of_actual_enum_route sc rt em lp ep ls route chosen body wire
  have cx := (old_source_context_after_unique_written_root ep es rt).2
  have fs := enum_stage_wire_preserves_all_ordered_fields wire
  refine ⟨packet,rep,w,make,?_,report⟩
  exact ⟨t,p,st,out,sel,em,lp,ls,es,route,chosen,rfl,⟨rfl,rfl,cx⟩,report,reads,marks,
    fs.1,fs.2.1,fs.2.2.1,fs.2.2.2.1,fs.2.2.2.2.1,fs.2.2.2.2.2.1,fs.2.2.2.2.2.2⟩

theorem made_enum_wire_reads_original_selected_problem
    {f : File} {q root : Nat} {c : Call} {rn name tag : String}
    {packet : Packet} {rep : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (spell : c.item.value = .variant name tag)
    (made : makeEnumPositiveWire588 f q = some (packet,rep,w)) :
    ExactEnumPositiveWire587 f q c root packet rep w := by
  let t := Emit574.emittedTape f q
  have em : Emit574.emit f q = some t := rfl
  obtain ⟨p,st,out,route,lp,ls,_,_⟩ := actual_written_enum_routes_exactly sc ca rt em spell
  cases chosen : out.elected with
  | none =>
    simp [makeEnumPositiveWire588,sc,em,lp,ls,route,chosen] at made
  | some sel =>
    obtain ⟨packet',rep',w',made',exactPacket,_⟩ :=
      selected_actual_enum_route_supplies_exact_packet sc ca rt em spell route chosen
    obtain ⟨pe,rwEq⟩ := Prod.mk.inj (Option.some.inj (made'.symm.trans made))
    obtain ⟨rr,ww⟩ := Prod.mk.inj rwEq
    subst packet'
    subst rep'
    subst w'
    exact exactPacket

theorem every_independent_enum_dictionary_is_made_and_checked
    {f : File} {q root : Nat} {c : Call} {rn name tag : String}
    {d : CommonRoleOutermostResolver.Dictionary}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (spell : c.item.value = .variant name tag) (ind : SelectsDictionary f c d) :
    ∃ packet rep w, makeEnumPositiveWire588 f q = some (packet,rep,w) ∧
      rep.dictionary = d ∧ checkEnumPositiveWire588 f q rep w = true := by
  obtain ⟨sel,selected,dict⟩ := ind
  have em : Emit574.emit f q = some (Emit574.emittedTape f q) := rfl
  obtain ⟨_,_,out,route,_,_,_,_,_,_,_,_,_,_,_,_,_,exactSelection⟩ :=
    actual_written_enum_routes_exactly sc ca rt em spell
  have chosen := (exactSelection sel).mpr selected
  obtain ⟨packet,rep,w,ran,_,hrep⟩ :=
    selected_actual_enum_route_supplies_exact_packet sc ca rt em spell route chosen
  have same := ids_of_same_original_election_are_unique hrep.2.1 dict
  exact ⟨packet,rep,w,ran,same,(enum_wire_gate_exact_all_finite_fields f q rep w).mpr ⟨packet,ran⟩⟩

theorem unchanged_scoped_enum_positive_wire_goal_holds : ScopedEnumPositiveWireGoal587 := by
  refine ⟨makeEnumPositiveWire588,checkEnumPositiveWire588,?_,?_,enum_wire_gate_exact_all_finite_fields⟩
  · intro f q root c rn name tag sc ca role item packet rep w ran
    exact made_enum_wire_reads_original_selected_problem sc ca role item ran
  · intro f q root c rn name tag d sc ca role item selected
    exact every_independent_enum_dictionary_is_made_and_checked sc ca role item selected

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
