import Yulang.GeneralDeclarativeI65I74G21DeclaredUnrollReplay538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Parameter Registry Declaration)
open GeneralDeclarativeWitnessConstructorModes357 (Environment Layout readUse)
open CommonRoleOutermostResolver (All₂)
open GeneralDeclarativeI65 (State)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (Wire)

theorem authentic_nominal_layout_is_in_the_same_registry_and_has_the_actual_arity538
    {e : Environment} {table : Registry} {key arity : Nat}
    (yes : authenticLayout e table key arity = true) :
    ∃ decl, table[key]? = some decl ∧ decl.length = arity := by
  unfold authenticLayout at yes
  cases found : readUse e key arity with
  | none => simp [found] at yes
  | some u =>
    cases mode : u.mode with
    | primitive _ => simp [found,mode] at yes
    | invariant => simp [found,mode] at yes
    | declared decl =>
      have length := u.kinded
      rw [mode] at length
      change u.declared.parameters = decl.map _ at length
      refine ⟨decl,?_,?_⟩
      · simpa [found,mode] using yes
      · have sizes := congrArg List.length length
        simpa only [List.length_map,u.exactArity] using sizes.symm

theorem complete_checked_original_tape_has_exact_installed_parameters_at_every_ordinal538
    {e : Environment} {table : Registry} {key arity : Nat} {left right tape}
    (yes : checkTape e table key arity left right tape = true) :
    ∃ decl, table[key]? = some decl ∧ tape.map Site.parameter = decl := by
  have checked := check_tape_exact.mp yes
  obtain ⟨decl,installed,dl⟩ := authentic_nominal_layout_is_in_the_same_registry_and_has_the_actual_arity538 checked.1
  have ordered := checked.2.2.2.1
  have tl : tape.length = arity := by simpa using congrArg List.length ordered
  refine ⟨decl,installed,List.ext_getElem (by simp [tl,dl]) ?_⟩
  intro i tin din
  have inside : i < tape.length := by simpa only [List.length_map] using tin
  let cell := tape[i]
  have address : tape[i]? = some cell := List.getElem?_eq_getElem inside
  have atRange := List.getElem?_range (n:=arity) (i:=i) (by simpa only [tl] using inside)
  have ord := congrArg (fun (ls : List Nat) => ls[i]?) ordered
  rw [List.getElem?_map,address,atRange] at ord
  have exactOrdinal : cell.ordinal = i := Option.some.inj ord
  obtain ⟨mode⟩ := (site_check_exact.mp (checked.2.2.2.2 cell (List.mem_of_getElem? address))).1
  have layout : mode.params = decl := Option.some.inj (mode.installed.symm.trans installed)
  have reads := mode.ordinal
  rw [layout,exactOrdinal,List.getElem?_eq_getElem din] at reads
  rw [List.getElem_map]
  exact (Option.some.inj reads).symm

theorem original_observed_arguments_keep_exact_parameters_of_the_checked_tape538
    {f left right tape args}
    (pairs : All₂ (ExactObservedOperand537 f left right) tape args) :
    args.map (fun a => a.typed.parameter) = tape.map Site.parameter := by
  induction pairs with
  | nil => rfl
  | cons head tail ih => simp [head.1.2.1,ih]

theorem original_parent_ticket_recovers_declared_registry_not_a_substitute_mask538
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wire cell}
    (declared : ExactNativeNodeWire537 s pos table wire cell) {key edges}
    (shape : cell.label = .nominal key edges) :
    ∃ layout, s.modes[key]? = some layout ∧ edges.map Prod.fst = layout.map Parameter.kind := by
  cases wire with
  | leaf origin arg proof =>
    obtain ⟨_,_,_,_,_,defn⟩ := declared
    rw [defn] at shape
    cases shape
  | parent origin children =>
    obtain ⟨_,seen,out,_,obs,read,defn⟩ := declared
    rw [defn] at shape
    change SortedNode537.nominal seen.frontier.key out = .nominal key edges at shape
    obtain ⟨rfl,rfl⟩ := SortedNode537.nominal.inj shape
    obtain ⟨_,_,frontier,kinds⟩ := obs
    obtain ⟨_,k,_,_,_,_,tape,_,built⟩ := frontier.2.1
    have sameConstructor := (GeneralNominalCenteredHeadMatExpressions.Expr.nominal.inj built).1
    obtain ⟨layout,exactLookup,params⟩ :=
      complete_checked_original_tape_has_exact_installed_parameters_at_every_ordinal538 tape
    have kept := original_observed_arguments_keep_exact_parameters_of_the_checked_tape538 kinds
    have allKinds := an_exact_edge_plan_preserves_every_original_kind_including_unvisited_ones537 read
    refine ⟨layout,sameConstructor ▸ exactLookup,?_⟩
    have mapped := congrArg (List.map Parameter.kind) (kept.trans params)
    simpa only [List.map_map,Function.comp_def,←allKinds] using mapped

theorem independent_native_table_supplies_its_exact_state_registry_at_every_parent538
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires}
    (ready : IndependentNativeTable537 s pos table wires) :
    ScopedDeclaredRegistry538 (fun i => (table i).label) s.modes := by
  intro i key edges shape
  exact original_parent_ticket_recovers_declared_registry_not_a_substitute_mask538 (ready.2.2 i) shape

theorem original_source_provenance_suffices_for_exact_declared_comparison_replay538
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires : Fin n → NativeNodeWire537 p n}
    (source : IndependentNativeTable537 s pos table wires)
    (root : Fin n) (value : (table root).label.kind = .value) :
    ((∃ (k : Nat) (w : Wire n k), replayDeclaredUnroll538 s pos table wires s.modes root w = some true) ↔
      DeclaredUnrollReturns538 (fun i => (table i).label) s.modes root) ∧
    ((∃ (k : Nat) (w : Wire n k), replayDeclaredUnroll538 s pos table wires s.modes root w = some false) ↔
      ¬ DeclaredUnrollReturns538 (fun i => (table i).label) s.modes root) :=
  the_declared_unroll_replay_reflects_both_signs_of_its_independent_walk538 rfl source
    (independent_native_table_supplies_its_exact_state_registry_at_every_parent538 source) root value

end Yulang.G21OriginalKind535
