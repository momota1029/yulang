import Yulang.GeneralDeclarativeI65I74SurfaceRunnerNFR588

/-! The receiver row check was not actually an independent extra
requirement once the physical problem is the author's exact lower. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open InputCoordinates475 (rawAt)
open GeneralDeclarativeHead320 (Equation)
open RawHandoff578 (withWrittenRoot atWrittenRoot old_source_context_after_unique_written_root)
open Runner588

private theorem receiver_not_a_named_item (q i : Nat) : NamedItemRow q i ≠ RootRow q := by
  intro eq
  have n := congrArg Equation.left eq
  simp [NamedItemRow,RootRow,itemType,receiverType] at n

private theorem receiver_not_a_recursive_rhs (q i : Nat) (r : RecBinder) :
    RecRhsRow i r ≠ RootRow q := by
  intro eq
  have n : 4 * i + 1 = 4 * q + 2 := congrArg Equation.left eq
  omega

theorem reference_input_has_unique_receiver_row (f : File) (q : Nat) (c : Call) (j : Nat) :
    (Raw576.equations f q c)[j]? = some (RootRow q) ↔ j = 0 := by
  cases j with
  | zero => simp [Raw576.equations]
  | succ k =>
    constructor
    · intro get
      have tail : RootRow q ∈ ((sourceItems f c.item.value).filterMap (Raw576.itemEquation q) ++
          (Raw576.recursiveRows f).map fun (i,_,r) => RecRhsRow i r) :=
        List.mem_of_getElem? get
      rcases List.mem_append.mp tail with left | right
      · obtain ⟨x,_,map⟩ := List.mem_filterMap.mp left
        cases x with
        | inr i => contradiction
        | inl i => exact False.elim (receiver_not_a_named_item q i (Option.some.inj map))
      · obtain ⟨⟨i,s,r⟩,_,eq⟩ := List.mem_map.mp right
        exact False.elim (receiver_not_a_recursive_rhs q i r eq)
    · intro impossible
      contradiction

theorem literal_lower_keeps_raw_equations_in_exact_order
    {f : File} {q : Nat} {c : Call} {p : Packet}
    (sc : SyntaxScope f) (ca : CallAt f q c) (lp : surfaceRunner588.lower f q = some p) :
    (rawAt p.problem).equations = Raw576.equations f q c := by
  let t := Emit574.emittedTape f q
  have em : Emit574.emit f q = some t := rfl
  have ht : ExactTape f q c t := Emit574.executable_tape_has_every_original_field sc ca
  obtain ⟨a,ea,_⟩ := Items576.itemOrigin_exact sc ca
  let typed := Lower576.fromOrigin f q c a
  have lowerTyped : Lower576.lower t = some typed := by
    have hcall := ht.actualCall.2
    cases got : t.atStatement t.callOwner with
    | none => simp [got] at hcall
    | some s =>
      have sCall : s.value = .invocation c := by
        simpa only [got,Option.map_some,Option.some.injEq] using hcall
      have got' : t.atStatement q = some s := by simpa only [ht.actualCall.1] using got
      simp only [Lower576.lower,Source576.fileFromTape_exact ht,Option.bind_some,ht.actualCall.1,
        got',sCall,ea,Option.map_some,typed]
  obtain ⟨p',st,lp',ep,ls,es⟩ := Lower578.exact_lower_of_source sc ca ht
  have sameTyped : p' = typed := Option.some.inj (lp'.symm.trans lowerTyped)
  subst p'
  obtain ⟨⟨j,n,role⟩,_⟩ := common_lowered_packet_has_original_root_and_context sc ca lp
  have made := (old_source_context_after_unique_written_root ep es role).1
  have generated : lowerAuthoredFile588 f q = some ⟨atWrittenRoot typed st j,f,q⟩ := by
    simp [lowerAuthoredFile588,sc,em,lowerTyped,ls,made]
  have equal := Option.some.inj (lp.symm.trans generated)
  subst p
  rfl

theorem reading_actual_receiver_forces_ordinal_zero
    {f : File} {q : Nat} {c : Call} {p : Packet} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c) (lp : surfaceRunner588.lower f q = some p)
    (reads : ReadsProblem p.problem q r w) : w.receiverRowOrdinal = 0 := by
  have atReceiver := reads.1
  rw [literal_lower_keeps_raw_equations_in_exact_order sc ca lp] at atReceiver
  exact (reference_input_has_unique_receiver_row f q c _).mp atReceiver

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
