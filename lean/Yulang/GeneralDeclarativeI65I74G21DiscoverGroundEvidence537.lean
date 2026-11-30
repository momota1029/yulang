import Yulang.GeneralDeclarativeI65I74G21OrderedGroundTable537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Model Fits)

def potentialGroundWires537 (s : State) (op : ObservedOperand537) : List GroundLeafWire537 :=
  let rows := normalAtoms537 s
  let ords := List.range rows.length
  [.inline .int,.inline .str,.inline .bool,.inline .unit] ++
    match readDirectLogicalOperand537 op with
    | some (.value slot) => ords.flatMap fun i =>
        match rows[i]?.bind valueUpperShape537 with
        | some (found,b) =>
          if found = slot then ords.map (GroundLeafWire537.valueRows slot b i) else []
        | none => []
    | some (.effectRow slot) => ords.map (GroundLeafWire537.rowUpperEmpty slot)
    | none => []

def discoverGroundWires537 (s : State) (op : ObservedOperand537) : List GroundLeafWire537 :=
  (potentialGroundWires537 s op).filter (checkGroundLeaf537 s op)

theorem finite_ground_search_finds_exactly_the_original_compatible_evidence537
    {s op w} : w ∈ discoverGroundWires537 s op ↔ ExactGroundLeaf537 s op w := by
  rw [discoverGroundWires537,List.mem_filter]
  constructor
  · intro h
    exact ground_leaf_checker_iff_original_local_syntax_and_atom_ordinals537.mp h.2
  · intro exact
    have chk := ground_leaf_checker_iff_original_local_syntax_and_atom_ordinals537.mpr exact
    refine ⟨?_,chk⟩
    cases w with
    | inline b =>
      cases b <;> simp [potentialGroundWires537]
    | valueRows slot b u l =>
      obtain ⟨direct,upper,lower⟩ := exact
      have atName := direct_qualified_operand_is_exactly_the_written_lower_reference537.mpr direct
      have known : (normalAtoms537 s)[u]?.bind valueUpperShape537 = some (slot,b) := by
        simp [upper,valueUpperShape537]
      have up := List.mem_range.mpr ((List.getElem?_eq_some_iff.mp upper).1)
      have down := List.mem_range.mpr ((List.getElem?_eq_some_iff.mp lower).1)
      unfold potentialGroundWires537
      apply List.mem_append_right
      simp only [atName]
      apply List.mem_flatMap.mpr
      exact ⟨u,up,by simp only [known,ite_true]; exact List.mem_map.mpr ⟨l,down,rfl⟩⟩
    | rowUpperEmpty slot ord =>
      obtain ⟨bind,upper⟩ := exact
      have atName := direct_qualified_operand_is_exactly_the_written_lower_reference537.mpr bind
      unfold potentialGroundWires537
      apply List.mem_append_right
      simp only [atName]
      exact List.mem_map.mpr ⟨ord,List.mem_range.mpr ((List.getElem?_eq_some_iff.mp upper).1),rfl⟩

def chooseGroundWire537 (s : State) (op : ObservedOperand537) : Option GroundLeafWire537 :=
  (discoverGroundWires537 s op).head?

theorem chosen_ground_wire_exists_iff_an_independent_ground_rule_is_available537
    {s op} : (∃ w, chooseGroundWire537 s op = some w) ↔ ∃ w, ExactGroundLeaf537 s op w := by
  constructor
  · rintro ⟨w,h⟩
    have member : w ∈ discoverGroundWires537 s op := by
      unfold chooseGroundWire537 at h
      revert h
      generalize eq : discoverGroundWires537 s op = ws
      cases ws with
      | nil => simp
      | cons w' ws =>
        intro h
        cases Option.some.inj h
        exact List.mem_cons_self ..
    exact ⟨w,finite_ground_search_finds_exactly_the_original_compatible_evidence537.mp member⟩
  · rintro ⟨w,rule⟩
    have member := finite_ground_search_finds_exactly_the_original_compatible_evidence537.mpr rule
    unfold chooseGroundWire537
    revert member
    generalize eq : discoverGroundWires537 s op = ws
    cases ws with
    | nil => simp
    | cons w' ws => intro _; exact ⟨w',rfl⟩

theorem chosen_ground_wire_replays_at_its_original_source537 {s op w}
    (ran : chooseGroundWire537 s op = some w) : checkGroundLeaf537 s op w = true := by
  have member : w ∈ discoverGroundWires537 s op := by
    unfold chooseGroundWire537 at ran
    revert ran
    generalize eq : discoverGroundWires537 s op = ws
    cases ws with
    | nil => simp
    | cons w' ws =>
      intro h
      cases Option.some.inj h
      exact List.mem_cons_self ..
  exact ground_leaf_checker_iff_original_local_syntax_and_atom_ordinals537.mpr
    (finite_ground_search_finds_exactly_the_original_compatible_evidence537.mp member)

end Yulang.G21OriginalKind535
