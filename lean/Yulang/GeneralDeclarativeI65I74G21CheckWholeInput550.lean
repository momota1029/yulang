import Yulang.GeneralDeclarativeI65I74G21CheckLocalPosition550

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Request)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint)
open CommonDeclaredNominalInspection (Parameter)
open Yulang.G21OriginalKind535

def matchingDeclaredArity21 (s : State) (key arity : Nat) : Bool :=
  match s.modes[key]? with
  | some ps => decide (ps.length = arity)
  | none => false

theorem matching_declared_arity_uses_the_original_mode_table
    (s : State) (key arity : Nat) :
    matchingDeclaredArity21 s key arity = true ↔
      ∃ ps : List Parameter, s.modes[key]? = some ps ∧ ps.length = arity := by
  cases read : s.modes[key]? <;> simp [matchingDeclaredArity21,read]

def checkAppInput21 (s : State) (U : G21SlotSupply) (K : PositiveK2Boundary s)
    (l r : Endpoint Nat) (key : Nat) (children : List Pattern) (c : G21Cell) : Bool :=
  K.check l && K.check r &&
  matchingDeclaredArity21 s key children.length &&
  actualArity key children.length l && actualArity key children.length r &&
  decide (c.physical.kinds.map Site.ordinal = List.range children.length) &&
  decide (c.payloads.length = children.length) &&
  c.physical.kinds.all (checkOrderedDeclaredPosition21 s U key children l r c)

def checkWholeActualInput21 (s : State) (q : Request) (candidate : Nat)
    (U : G21SlotSupply) (K : PositiveK2Boundary s) (c : G21Cell) : Bool :=
  match readOriginalKindInput s q (c.physical.wire candidate) with
  | some a =>
    match a.written with
    | .app key children => checkAppInput21 s U K a.left.endpoint a.right.endpoint key children c
    | _ => false
  | none => false

theorem a_checked_declared_application_has_all_its_actual_kind_and_payload_positions
    (s : State) (U : G21SlotSupply) (K : PositiveK2Boundary s)
    (l r : Endpoint Nat) (key : Nat) (children : List Pattern) (c : G21Cell) :
    checkAppInput21 s U K l r key children c = true ↔
      K.check l = true ∧ K.check r = true ∧
      (∃ ps : List Parameter, s.modes[key]? = some ps ∧ ps.length = children.length) ∧
      actualArity key children.length l = true ∧ actualArity key children.length r = true ∧
      c.physical.kinds.map Site.ordinal = List.range children.length ∧ c.payloads.length = children.length ∧
      ∀ st ∈ c.physical.kinds, ∃ raw x y wire,
        Nonempty (ModeEvidence s.current.environment s.modes key children.length st) ∧
        children[st.ordinal]? = some raw ∧
        atPosition key st.ordinal l = some x ∧ atPosition key st.ordinal r = some y ∧
        physicalKind x = st.parameter.kind ∧ physicalKind y = st.parameter.kind ∧
        c.payloads[st.ordinal]? = some wire ∧ U.written s (c.physical.ordinal,st.ordinal) raw st x y wire := by
  simp only [checkAppInput21,Bool.and_eq_true_iff,matching_declared_arity_uses_the_original_mode_table,
    decide_eq_true_eq,List.all_eq_true,and_assoc]
  constructor
  · rintro ⟨kl,kr,ar,al,ar',sites,codes,each⟩
    exact ⟨kl,kr,ar,al,ar',sites,codes,fun st m =>
      (a_position_certificate_is_exact_for_kind_formal_and_original_lowering s U key children l r c st al ar').mp (each st m)⟩
  · rintro ⟨kl,kr,ar,al,ar',sites,codes,each⟩
    exact ⟨kl,kr,ar,al,ar',sites,codes,fun st m =>
      (a_position_certificate_is_exact_for_kind_formal_and_original_lowering s U key children l r c st al ar').mpr (each st m)⟩

theorem one_actual_original_input_checks_its_full_mixed_position_boundary_exactly
    (s : State) (q : Request) (candidate : Nat) (U : G21SlotSupply)
    (K : PositiveK2Boundary s) (c : G21Cell) :
    checkWholeActualInput21 s q candidate U K c = true ↔ ActualLocalPosition21 s q candidate K U c := by
  unfold checkWholeActualInput21
  split
  next a ready =>
    split
    next key children written =>
      constructor
      · intro verified
        exact ⟨a,key,children,written,
          (a_checked_declared_application_has_all_its_actual_kind_and_payload_positions
            s U K a.left.endpoint a.right.endpoint key children c).mp verified⟩
      · rintro ⟨b,name,kids,got,good⟩
        have identity := the_original_kind_receipt_is_unique_on_the_four_raw_ordinals b a
        cases identity
        have same := Pattern.app.inj (written.symm.trans got)
        obtain ⟨rfl,rfl⟩ := same
        exact (a_checked_declared_application_has_all_its_actual_kind_and_payload_positions
          s U K a.left.endpoint a.right.endpoint key children c).mpr good
    next notApp =>
      constructor
      · intro h; cases h
      · rintro ⟨b,key,children,got,_⟩
        have identity := the_original_kind_receipt_is_unique_on_the_four_raw_ordinals b a
        cases identity
        exact False.elim (notApp key children got)
  next absent =>
    constructor
    · intro h; cases h
    · rintro ⟨a,_⟩
      have impossible := absent.symm.trans (every_independent_original_kind_receipt_is_read_by_the_original_reader a)
      cases impossible

end Yulang.I107FixedGoals550
