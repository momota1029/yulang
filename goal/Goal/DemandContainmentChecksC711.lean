import Goal.ExecutableAuditC711
import Goal.ApplyPrincipal

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.DemandContainmentChecksC711

abbrev dInt : Demand := .arrow .int .unit
abbrev dBool : Demand := .arrow .bool .unit
abbrev fromInt : MonoTy := .arrow dInt .unit
abbrev toBoth : MonoTy := .arrow (.inter dInt dBool) .unit

theorem old_routes_miss :
    SubtypeWitness.checkAt (GroundCheck.nodeCount fromInt + GroundCheck.nodeCount toBoth)
      fromInt toBoth = false ∧
    RecordDecision.check fromInt toBoth = none ∧
    SubtypeWitness.normalizedCheck fromInt toBoth = false := ⟨rfl,rfl,rfl⟩

theorem nested_call_is_now_checked : SubtypeWitness.check fromInt toBoth = true := rfl

theorem nested_call_is_sound : Subtype fromInt toBoth :=
  SubtypeWitness.check_sound _ _ nested_call_is_now_checked

abbrev funArg : MonoTy := .arrow .int .unit

/-- Reversing the inclusion admits an actual higher-order call that the
intersection demand would incorrectly require to handle Bool. -/
theorem reverse_order_is_false : ¬ Subtype toBoth fromInt := by
  have argumentAccepts : Accepts CastTable.empty funArg dInt :=
    (GroundCheck.accepts_iff _ _).mp rfl
  have sourceAccepts : Accepts CastTable.empty fromInt (.arrow funArg .unit) :=
    FunctionOrder.arrow_accepts_intro _ _ _ _ _ argumentAccepts
      ((GroundCheck.accepts_iff _ _).mp rfl)
  intro h
  have test := h CastTable.empty (.arrow funArg .unit) sourceAccepts 2
    (.call funArg .trivial) ⟨fun _ seen => seen,True.intro⟩
  have needs : Probe.holdsAt CastTable.empty 1 (.inter dInt dBool) (.call .bool .trivial) :=
    (Order.demand_inter_probes _ _ _ _ _).mpr (.inr ⟨fun _ p => p,True.intro⟩)
  have bad := test.1 _ needs
  have abs := bad.1 .int (Or.inl rfl)
  exact abs.elim (fun impossible => by cases impossible) False.elim

theorem reverse_order_stays_rejected : SubtypeWitness.check toBoth fromInt = false := rfl

abbrev shallow : Demand := .record (.cons 0 .unit .nil)
abbrev wide : Demand := .record (.cons 0 .unit (.cons 1 dInt .nil))
abbrev hidden : Demand := .record (.cons 0 .bool (.cons 0 .unit .nil))

theorem width_contributes_to_the_left_leaf :
    DemandContainment.check (.inter shallow dBool) (.inter wide dBool) = true := rfl

theorem first_visible_label_is_used :
    DemandContainment.check shallow hidden = false := rfl

abbrev combinedField : Demand := .record (.cons 0 (.inter .int .bool) .nil)
abbrev splitField : Demand :=
  .inter (.record (.cons 0 .int .nil)) (.record (.cons 0 .bool .nil))

theorem raw_does_not_combine_the_record_meet :
    DemandContainment.check combinedField splitField = false := rfl

theorem prepared_compare_preserves_the_two_requirements :
    DemandContainment.preparedCheck combinedField splitField = true := rfl

theorem composed_higher_order_record_comparison :
    SubtypeWitness.check
      (.arrow (.record (.cons 0 (.inter dInt dBool) .nil)) .unit)
      (.arrow (.inter (.record (.cons 0 dInt .nil)) (.record (.cons 0 dBool .nil))) .unit)
      = true := rfl

abbrev packet : Scheme :=
  ⟨0,[.subtype (fromInt.subst (fun _ i => Empty.elim i))
               (toBoth.subst (fun _ i => Empty.elim i))],.unit⟩

theorem installed_checker_accepts_the_bounds : LexicalWitness.hasWitness packet = true :=
  LexicalWitness.first_proposal_accepts _ rfl

theorem packet_has_an_instance : ∃ t, packet.Instance t :=
  LexicalWitness.witnessed _ installed_checker_accepts_the_bounds

#guard SubtypeWitness.check fromInt toBoth
#guard !SubtypeWitness.check toBoth fromInt
#guard DemandContainment.check (.inter shallow dBool) (.inter wide dBool)
#guard !DemandContainment.check shallow hidden

#print axioms nested_call_is_sound
#print axioms reverse_order_is_false
#print axioms packet_has_an_instance

end Yulang.Goal.DemandContainmentChecksC711
