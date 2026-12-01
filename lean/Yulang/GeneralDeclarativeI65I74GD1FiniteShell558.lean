import Yulang.GeneralDeclarativeI65I74GD1FixedGoal557

namespace Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557

open GeneralDeclarationPatterns
open GeneralDeclarations (Clause Declaration)
open GeneralDeclarativeWitnessDeclaredState357 (Current authoredRegistry)
open GeneralSourceMetadataBundle291 (SourceBundle registry)
open GeneralSourceMetadataFiniteLookup291 (get)
open GeneralSourceMetadataRoles291 (index)

private def constructorView558 (c : Constructor) : Nat × List ParameterKind :=
  (c.name, c.parameters)

private theorem constructorView_injective558 :
    ∀ a b : Constructor, constructorView558 a = constructorView558 b ↔ a = b := by
  intro a b
  cases a
  cases b
  simp [constructorView558,and_comm]

private theorem constructor_view_option_exact558 (x : Option Constructor) (c : Constructor) :
    x.map constructorView558 = some (constructorView558 c) ↔ x = some c := by
  cases x <;> simp [constructorView_injective558]

def checkNamedTypeConstructor558 (src : SourceBundle) (key : Nat) : Bool :=
  match (registry src).constructors key with
  | none => false
  | some c =>
    decide (c.name = key) &&
    c.parameters.all (fun k => decide (k = .type)) &&
    src.declared.rows.any (fun row =>
      decide (row.key = key ∧ row.ctor.map constructorView558 = some (constructorView558 c)))

theorem named_type_constructor_exact558 (cur : Current) (key : Nat) :
    checkNamedTypeConstructor558 cur.environment.source key = true ↔ NamedTypeConstructor cur key := by
  unfold checkNamedTypeConstructor558 NamedTypeConstructor
  change _ ↔ ∃ row ∈ cur.environment.source.declared.rows, row.key = key ∧
    ∃ c : Constructor, row.ctor = some c ∧
      (registry cur.environment.source).constructors key = some c ∧
      c.name = key ∧ ∀ k ∈ c.parameters, k = .type
  cases h : (registry cur.environment.source).constructors key with
  | none => simp
  | some c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.any_eq_true, constructor_view_option_exact558]
    constructor
    · rintro ⟨⟨named,kinds⟩,row,actual,rowKey,rowCtor⟩
      exact ⟨row,actual,rowKey,c,rowCtor,rfl,named,kinds⟩
    · rintro ⟨row,actual,rowKey,cc,ctor,seen,named,kinds⟩
      have same := Option.some.inj seen
      subst cc
      exact ⟨⟨named,kinds⟩,row,actual,rowKey,ctor⟩

def checkNamedOutputFreeRole558 (src : SourceBundle) (key : Nat) : Bool :=
  match get key (index src.roles) with
  | none => false
  | some row => row.outputs.isEmpty

theorem named_output_free_role_exact558 (cur : Current) (key : Nat) :
    checkNamedOutputFreeRole558 cur.environment.source key = true ↔ NamedOutputFreeRole cur key := by
  unfold checkNamedOutputFreeRole558 NamedOutputFreeRole
  dsimp only
  cases h : get key (index cur.environment.source.roles) with
  | none => simp
  | some row =>
    rw [List.isEmpty_iff]
    constructor
    · intro out
      have real := GeneralSourceMetadataRoles291.indexed h
      exact ⟨row,real.1,real.2,out,rfl⟩
    · rintro ⟨other,_,_,out,seen⟩
      have same := Option.some.inj seen
      subst other
      exact out

mutual
  def checkWrittenTypePattern558 (src : SourceBundle) : Pattern → Bool
    | .var _ => true
    | .app k args => checkNamedTypeConstructor558 src k && checkWrittenTypeArgs558 src args
    | _ => false

  def checkWrittenTypeArgs558 (src : SourceBundle) : List Pattern → Bool
    | [] => true
    | a :: rest => checkWrittenTypePattern558 src a && checkWrittenTypeArgs558 src rest
end

mutual
  theorem written_type_pattern_exact558 (cur : Current) (p : Pattern) :
      checkWrittenTypePattern558 cur.environment.source p = true ↔ WrittenTypePattern cur p := by
    cases p with
    | var v =>
      exact ⟨fun _ => .var v, fun _ => rfl⟩
    | app k args =>
      change (_ && _) = true ↔ _
      rw [Bool.and_eq_true, named_type_constructor_exact558 cur k,
        written_type_args_exact558 cur args]
      exact ⟨fun h => .app h.1 h.2, fun h => by cases h; exact ⟨‹_›,‹_›⟩⟩
    | record l p tail =>
      constructor
      · intro h
        change false = true at h
        cases h
      · intro h
        cases h
    | variant t p =>
      constructor
      · intro h
        change false = true at h
        cases h
      · intro h
        cases h
    | join p q =>
      constructor
      · intro h
        change false = true at h
        cases h
      · intro h
        cases h

  theorem written_type_args_exact558 (cur : Current) (args : List Pattern) :
      checkWrittenTypeArgs558 cur.environment.source args = true ↔ WrittenTypeArgs cur args := by
    cases args with
    | nil => simp [checkWrittenTypeArgs558, WrittenTypeArgs]
    | cons p rest =>
      change (_ && _) = true ↔ WrittenTypeArgs cur (p :: rest)
      rw [Bool.and_eq_true, written_type_pattern_exact558 cur p,
        written_type_args_exact558 cur rest]
      constructor
      · rintro ⟨item,tail⟩ a ha
        rcases List.mem_cons.mp ha with equal | later
        · subst a; exact item
        · exact tail a later
      · intro all
        exact ⟨all p List.mem_cons_self, fun a ha => all a (List.mem_cons_of_mem p ha)⟩
end

def checkRawFiniteShell558 (src : SourceBundle) (d : Declaration) : Bool :=
  decide (d.head ≠ []) &&
  checkNamedOutputFreeRole558 src d.role &&
  checkWrittenTypeArgs558 src d.head &&
  decide (d.associated = []) && decide (d.outputBinders = []) &&
  d.requirements.all (fun c =>
    checkNamedOutputFreeRole558 src c.role && decide (c.outputs = []) &&
      checkWrittenTypeArgs558 src c.arguments)

theorem raw_finite_shell_exact558 (cur : Current) (d : Declaration)
    (present : d ∈ (authoredRegistry cur).declarations) :
    checkRawFiniteShell558 cur.environment.source d = true ↔ NamedFiniteShellFragment cur d := by
  unfold checkRawFiniteShell558 NamedFiniteShellFragment
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    named_output_free_role_exact558, written_type_args_exact558, and_assoc, present, true_and]

def checkOriginalPositiveWire558 (src : SourceBundle) (d : Declaration) (w : PositiveWire) : Bool :=
  decide (src.declarations[w.declarationOrdinal]? = some d) &&
  decide (w.captureSupport = LiteralCaptureSupport d) &&
  decide (w.clauseOrdinals = List.range d.requirements.length)

theorem original_positive_wire_exact558 (cur : Current) (d : Declaration) (w : PositiveWire) :
    checkOriginalPositiveWire558 cur.environment.source d w = true ↔
      OriginalPositiveWire cur d w := by
  simp [checkOriginalPositiveWire558, OriginalPositiveWire, authoredRegistry, registry, and_assoc]

end Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557
