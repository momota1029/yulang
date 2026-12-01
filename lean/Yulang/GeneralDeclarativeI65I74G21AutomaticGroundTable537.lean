import Yulang.GeneralDeclarativeI65I74G21DiscoverGroundEvidence537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Model Fits)

def prepareGroundWires537 (s : State) (os : List ObservedOperand537) :
    Option (List GroundLeafWire537) :=
  os.mapM (chooseGroundWire537 s)

def discoverGroundTable537 (s : State) (os : List ObservedOperand537) :
    Option (List GroundColor537) := do
  let ws ← prepareGroundWires537 s os
  readGroundRows537 s os ws

private theorem no_chosen_ground_wire_is_detached537 {s os ws}
    (ok : prepareGroundWires537 s os = some ws) :
    readGroundRows537 s os ws = some (ws.map GroundLeafWire537.color) := by
  induction os generalizing ws with
  | nil =>
    cases Option.some.inj ok
    rfl
  | cons a as ih =>
    change ((a::as).mapM (chooseGroundWire537 s)) = some ws at ok
    rw [List.mapM_cons] at ok
    obtain ⟨w,atHead,remaining⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest,atTail,done⟩ := Option.bind_eq_some_iff.mp remaining
    cases Option.some.inj done
    have check := chosen_ground_wire_replays_at_its_original_source537 atHead
    have next := ih atTail
    simp [readGroundRows537,check,next]

theorem automatic_ground_table_has_full_relative_existence537
    {s os} :
    (∃ cs, discoverGroundTable537 s os = some cs) ↔
      ∀ a ∈ os, ∃ w, ExactGroundLeaf537 s a w := by
  constructor
  · rintro ⟨cs,ok⟩
    obtain ⟨ws,created,unused⟩ := Option.bind_eq_some_iff.mp ok
    clear unused ok cs
    induction os generalizing ws with
    | nil => simp
    | cons old rest ih =>
      change ((old::rest).mapM (chooseGroundWire537 s)) = some ws at created
      rw [List.mapM_cons] at created
      obtain ⟨head,localRead,remaining⟩ := Option.bind_eq_some_iff.mp created
      obtain ⟨tail,more,_⟩ := Option.bind_eq_some_iff.mp remaining
      intro a member
      rcases List.mem_cons.mp member with rfl|inside
      · exact chosen_ground_wire_exists_iff_an_independent_ground_rule_is_available537.mp ⟨head,localRead⟩
      · exact ih tail more a inside
  · intro possible
    have witness : ∃ ws, prepareGroundWires537 s os = some ws := by
      induction os with
      | nil => exact ⟨[],rfl⟩
      | cons a as ih =>
        obtain ⟨w,r⟩ := chosen_ground_wire_exists_iff_an_independent_ground_rule_is_available537.mpr
          (possible a (List.mem_cons_self ..))
        obtain ⟨ws,rest⟩ := ih (fun b h => possible b (List.mem_cons_of_mem _ h))
        have h : as.mapM (chooseGroundWire537 s) = some ws := rest
        exact ⟨w::ws,by simp [prepareGroundWires537,List.mapM_cons,r,h]⟩
    obtain ⟨ws,make⟩ := witness
    exact ⟨ws.map GroundLeafWire537.color,by simp [discoverGroundTable537,make,no_chosen_ground_wire_is_detached537 make]⟩

theorem automatically_read_ground_table_agrees_with_any_other_exact_table_in_one_fit537
    {s os ws cs ds} (automatic : discoverGroundTable537 s os = some cs)
    (read : readGroundRows537 s os ws = some ds) (m : Model) (fit : Fits s m) : cs = ds := by
  obtain ⟨_,_,exact⟩ := Option.bind_eq_some_iff.mp automatic
  exact alternate_complete_ground_tables_do_not_depend_on_which_bounds_were_supplied537 exact read m fit

end Yulang.G21OriginalKind535
