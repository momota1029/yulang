import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereExamples579
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereOrder579

/-! Close the unmodified C579 goal with the actual tape lowerer.
The producer has no candidate choice or constructor interpretation. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Complete580
open Boundary577 (original_ordinal_is_covered)
open GeneralDeclarativeHead320 (Equation)

theorem declaration_matches_iff_written_method {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {i : Nat} {d : Impl} {row : GeneralDeclarations.Declaration}
    (typed : ExactCallTyping f q c p.call) (declared : RegistryRow f i d row) :
    matchesRole p row.role = true ↔ d.method = c.method := by
  obtain ⟨r,h,eq⟩ := declared.2.1
  rw [eq,matches_role_exact typed]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨b,v,sig,hr⟩ := h
    obtain ⟨b',v',sig',hr'⟩ := hn
    have same := Option.some.inj (hr.symm.trans hr')
    have handles := congrArg (fun stat : Statement => match stat with
      | .role _ _ _ method _ => some method
      | _ => none) same
    exact Option.some.inj handles
  · intro yes
    rw [yes] at h
    exact ⟨d.roleName,h⟩

theorem first_receiver_of_actual_prefix {f : File} {q : Nat} {c : Call} {t : Tape}
    {p : TypedPrefix} (tapeExact : ExactTape f q c t) (got : Lower576.lower t = some p) :
    p.equations[0]? = some (RootRow q) ∧
      argument p.call.receiverSlot p.call.listCtor p.equations = some (itemType q) := by
  rw [Coherence576.lower_exact_tape_read_formula tapeExact] at got
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp got
  exact ⟨rfl,argument_from_physical_row (by rfl)⟩

theorem receipt_sound {f : File} {q : Nat} {c : Call} {p : TypedPrefix} {s : Stage}
    (typed : ExactCallTyping f q c p.call) (stage : ExactStage f q c p s)
    {w : WhereSeed} {x : Receipt} (there : w ∈ s.whereSeeds)
    (got : receiptAt p s (itemType q) w = some x) : Original f q c x := by
  have written := (stage.exactWhereSeeds _).mp there
  cases hr : s.registry[w.registryOrdinal]? with
  | none => simp [receiptAt,hr] at got
  | some r =>
      by_cases gates : r.source = w.source ∧ matchesRole p r.declaration.role = true
      · simp [receiptAt,hr,gates] at got
        subst x
        obtain ⟨d,loc,origin,_,_⟩ := stage.exactRegistry w.registryOrdinal r hr
        have eq := (declaration_matches_iff_written_method typed origin).mp gates.2
        obtain ⟨i,role,keyEq⟩ := origin.2.1
        refine ⟨written,⟨d,i,?_,?_,eq,keyEq⟩,rfl,rfl,rfl,typed.receiverSlot,rfl,?_⟩
        · simpa only [gates.1] using loc
        · simpa only [eq] using role
        · simp only [typed.owner]
      · simp [receiptAt,hr,gates] at got

theorem every_original_receipt_is_read {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {s : Stage} (sc : SyntaxScope f)
    (typed : ExactCallTyping f q c p.call) (stage : ExactStage f q c p s)
    {x : Receipt} (written : Original f q c x) :
    x ∈ s.whereSeeds.filterMap (receiptAt p s (itemType q)) := by
  have member := (stage.exactWhereSeeds x.parent).mpr written.1
  obtain ⟨d,_,loc,_,methodEq,_⟩ := written.2.1
  obtain ⟨r,hr,physical,represent,_,_⟩ := original_ordinal_is_covered stage loc
  have methodMatch := (declaration_matches_iff_written_method typed represent).mpr methodEq
  let y : Receipt := ⟨x.parent,r.declaration.role,0,0,0,p.call.receiverSlot,itemType q,[p.call.owner,0]⟩
  have got : receiptAt p s (itemType q) x.parent = some y := by
    simp [receiptAt,hr,physical,methodMatch,y]
  have good := receipt_sound typed stage member got
  have identical : y = x := original_functional_at_registry_ordinal sc good written rfl
  exact List.mem_filterMap.mpr ⟨x.parent,member,identical ▸ got⟩

theorem every_actual_source_has_exact_position_readback
    (f : File) (q : Nat) (c : Call) (sc : SyntaxScope f) (hc : CallAt f q c) :
    ∃ t xs, Emit574.emit f q = some t ∧ ExactTape f q c t ∧ read t = some xs ∧
      ∀ x, x ∈ xs ↔ Original f q c x := by
  let t := Emit574.emittedTape f q
  have ht : ExactTape f q c t := Emit574.executable_tape_has_every_original_field sc hc
  obtain ⟨p,s,lp,ep,ls,es⟩ := Lower578.exact_lower_of_source sc hc ht
  let xs := s.whereSeeds.filterMap (receiptAt p s (itemType q))
  have slot := (first_receiver_of_actual_prefix ht lp).2
  refine ⟨t,xs,rfl,ht,?_,?_⟩
  · simp [read,lp,ls,atStages,slot,xs]
  · intro x
    constructor
    · intro m
      obtain ⟨w,there,got⟩ := List.mem_filterMap.mp m
      exact receipt_sound ep.exactOccurrence es there got
    · exact every_original_receipt_is_read sc ep.exactOccurrence es

/-- The frozen C579 statement, not a replacement with added premises. -/
theorem frozen_nominal_where_goal_holds : SurfaceNominalWhereGoal579 :=
  ⟨read,every_actual_source_has_exact_position_readback⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Complete580
