import Yulang.GeneralDeclarativeI65I74GD1FiniteShell558
import Yulang.GeneralDeclarativeI65I74GD1PlainDescent558
import Yulang.GeneralDeclarativeI65I74GD1BadCapture558

namespace Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557

open GeneralDeclarationPatterns
open GeneralDeclarations (Clause Declaration)
open GeneralDeclarativeWitnessDeclaredState357 (Current authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralSourceMetadataBundle291 (SourceBundle registry)
open GeneralSourceMetadataRoles291 (roleTable RoleRow)

private theorem named_role_has_no_associated_slot558 (cur : Current) (k name : Nat)
    (real : NamedOutputFreeRole cur k) :
    ((authoredRegistry cur).roles k).assoc name = none := by
  obtain ⟨row,_,_,out,found⟩ := real
  change ((roleTable cur.environment.source.roles) k).assoc name = none
  unfold roleTable
  rw [found]
  simp [RoleRow.interpret, out, GeneralSourceMetadataFiniteLookup291.get]

def checkOutputFreeSignature558 (src : SourceBundle) (d : Declaration) : Bool :=
  decide (d.head.length = ((registry src).roles d.role).arity) &&
    d.requirements.all (fun c => decide (c.arguments.length = ((registry src).roles c.role).arity))

theorem output_free_signature_exact558 (cur : Current) (d : Declaration)
    (shell : NamedFiniteShellFragment cur d) :
    checkOutputFreeSignature558 cur.environment.source d = true ↔
      d.Signature (authoredRegistry cur).roles := by
  rcases shell with ⟨_,_,role,_,noAssoc,_,whereShape⟩
  unfold checkOutputFreeSignature558
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨headArity,whereArity⟩
    refine ⟨headArity, ?_, ?_, ?_⟩
    · simp [noAssoc]
    · intro name body present
      rw [named_role_has_no_associated_slot558 cur d.role name role] at present
      cases present
    · intro child member
      refine ⟨whereArity child member, ?_⟩
      simp [(whereShape child member).2.1]
  · intro sig
    exact ⟨sig.1, fun child seen => (sig.2.2.2 child seen).1⟩

def checkOutputFreeLexical558 (d : Declaration) : Bool :=
  decide ((d.requirements.map Clause.id).Nodup) &&
    d.requirements.all (fun c => (variablesArgs (normalizeArgs c.arguments)).all
      (fun n => decide (n ∈ d.inputNames)))

theorem output_free_lexical_exact558 (cur : Current) (d : Declaration)
    (shell : NamedFiniteShellFragment cur d) :
    checkOutputFreeLexical558 d = true ↔
      d.Identified ∧ d.Produced ∧ d.OutputOnly ∧ d.Scoped := by
  rcases shell with ⟨_,_,_,_,noAssoc,noBinders,whereShape⟩
  unfold checkOutputFreeLexical558
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨ids,sc⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨ids, by simp [noAssoc], by simp [noAssoc],
        by simp [Declaration.outputNames,noBinders], ?_⟩
      intro child seen
      simp [(whereShape child seen).2.1]
    · simp [Declaration.Produced,noBinders]
    · simp [Declaration.OutputOnly,Declaration.outputNames,noBinders]
    · refine ⟨sc, by simp [noAssoc], ?_⟩
      intro child seen e he
      have out := (whereShape child seen).2.1
      rw [out] at he
      cases he
  · rintro ⟨ids,_,_,sc⟩
    exact ⟨ids.1,sc.1⟩

mutual
  def checkPlainArity558 (src : SourceBundle) : Pattern → Bool
    | .var _ => true
    | .app k args =>
      (match (registry src).constructors k with
        | none => false
        | some c => decide (c.parameters.length = args.length)) &&
          checkPlainArgsArity558 src args
    | _ => false
  def checkPlainArgsArity558 (src : SourceBundle) : List Pattern → Bool
    | [] => true
    | p :: ps => checkPlainArity558 src p && checkPlainArgsArity558 src ps
end

mutual
  theorem check_plain_pattern_arity_exact558 (cur : Current) (p : Pattern)
      (known : WrittenTypePattern cur p) :
      checkPlainArity558 cur.environment.source p = true ↔
        WellScoped (authoredRegistry cur).constructors p := by
    cases p with
    | var v => simp [checkPlainArity558, WellScoped]
    | app k args =>
      cases known with
      | app actual children =>
        simp only [checkPlainArity558, WellScoped, Bool.and_eq_true]
        rw [check_plain_args_arity_exact558 cur args children]
        change ((_ ) = true ∧ _) ↔ ((∃ c, (registry cur.environment.source).constructors k =
          some c ∧ c.parameters.length = args.length) ∧ _)
        cases h : (registry cur.environment.source).constructors k with
        | none => simp
        | some c => simp
    | record label p q => cases known
    | variant tag p => cases known
    | join p q => cases known
  theorem check_plain_args_arity_exact558 (cur : Current) (args : List Pattern)
      (known : WrittenTypeArgs cur args) :
      checkPlainArgsArity558 cur.environment.source args = true ↔
        ArgsWellScoped (authoredRegistry cur).constructors args := by
    cases args with
    | nil => simp [checkPlainArgsArity558, ArgsWellScoped]
    | cons p rest =>
      have hp := known p (List.mem_cons_self)
      have hr : WrittenTypeArgs cur rest := fun a got => known a (List.mem_cons_of_mem p got)
      simp only [checkPlainArgsArity558, ArgsWellScoped, Bool.and_eq_true]
      rw [check_plain_pattern_arity_exact558 cur p hp, check_plain_args_arity_exact558 cur rest hr]
end

def checkOutputFreeBodyArities558 (src : SourceBundle) (d : Declaration) : Bool :=
  checkPlainArgsArity558 src d.head &&
    d.requirements.all (fun c => checkPlainArgsArity558 src c.arguments)

theorem output_free_body_arities_exact558 (cur : Current) (d : Declaration)
    (shell : NamedFiniteShellFragment cur d) :
    checkOutputFreeBodyArities558 cur.environment.source d = true ↔
      d.ConstructorScoped (authoredRegistry cur).constructors := by
  rcases shell with ⟨_,_,_,headKnown,noAssoc,_,whereShape⟩
  unfold checkOutputFreeBodyArities558
  simp only [Bool.and_eq_true,List.all_eq_true]
  rw [check_plain_args_arity_exact558 cur d.head headKnown]
  constructor
  · rintro ⟨head,body⟩
    refine ⟨head, ?_, by simp [noAssoc]⟩
    intro child original
    have sh := whereShape child original
    refine ⟨(check_plain_args_arity_exact558 cur child.arguments sh.2.2).mp
      (body child original), ?_⟩
    simp [sh.2.1]
  · intro whole
    refine ⟨whole.1, ?_⟩
    intro child seen
    exact (check_plain_args_arity_exact558 cur child.arguments
      (whereShape child seen).2.2).mpr (whole.2.1 child seen).1

def checkWrittenDeclarationDescent558 (d : Declaration) : Bool :=
  d.requirements.all (fun c => checkSmaller d.head c.arguments)

theorem written_declaration_descent_exact558 (cur : Current) (d : Declaration)
    (shell : NamedFiniteShellFragment cur d) :
    checkWrittenDeclarationDescent558 d = true ↔
      ∀ c ∈ d.requirements, Smaller d.head c.arguments ∧ StableSmaller d.head c.arguments := by
  rcases shell with ⟨_,_,_,headKnown,_,_,whereShape⟩
  unfold checkWrittenDeclarationDescent558
  rw [List.all_eq_true]
  constructor <;> intro all c seen
  · exact (written_type_descent_check_exact558 d.head c.arguments headKnown
      (whereShape c seen).2.2).mp (all c seen)
  · exact (written_type_descent_check_exact558 d.head c.arguments headKnown
      (whereShape c seen).2.2).mpr (all c seen)

def verifyPositive558 (src : SourceBundle) (d : Declaration) (wire : PositiveWire) : Bool :=
  checkOriginalPositiveWire558 src d wire &&
  checkRawFiniteShell558 src d &&
  checkOutputFreeSignature558 src d &&
  checkOutputFreeLexical558 d &&
  checkOutputFreeBodyArities558 src d &&
  checkWrittenDeclarationDescent558 d

theorem verify_positive_exact558 (cur : Current) (d : Declaration) (wire : PositiveWire) :
    verifyPositive558 cur.environment.source d wire = true ↔
      NamedFiniteShellFragment cur d ∧ OriginalPositiveWire cur d wire ∧
        DeclarationReady (authoredRegistry cur) d := by
  unfold verifyPositive558
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨origin,shape⟩,signature⟩,lexical⟩,arities⟩,descent⟩
    have actual := (original_positive_wire_exact558 cur d wire).mp origin
    have present : d ∈ (authoredRegistry cur).declarations := List.mem_of_getElem? actual.1
    have shell := (raw_finite_shell_exact558 cur d present).mp shape
    obtain ⟨id,prod,outputs,scope⟩ := (output_free_lexical_exact558 cur d shell).mp lexical
    exact ⟨shell,actual,⟨(output_free_signature_exact558 cur d shell).mp signature,
      id,prod,outputs,scope,(output_free_body_arities_exact558 cur d shell).mp arities,
      (written_declaration_descent_exact558 cur d shell).mp descent⟩⟩
  · rintro ⟨shell,actual,ready⟩
    exact ⟨⟨⟨⟨⟨(original_positive_wire_exact558 cur d wire).mpr actual,
      (raw_finite_shell_exact558 cur d shell.1).mpr shell⟩,
      (output_free_signature_exact558 cur d shell).mpr ready.signature⟩,
      (output_free_lexical_exact558 cur d shell).mpr
        ⟨ready.identified,ready.produced,ready.outputOnly,ready.scopeOK⟩⟩,
      (output_free_body_arities_exact558 cur d shell).mpr ready.constructorScoped⟩,
      (written_declaration_descent_exact558 cur d shell).mpr ready.descent⟩

theorem verify_positive_complete558 (cur : Current) (d : Declaration)
    (shell : NamedFiniteShellFragment cur d) (ready : DeclarationReady (authoredRegistry cur) d) :
    ∃ wire, verifyPositive558 cur.environment.source d wire = true := by
  obtain ⟨ordinal,seen⟩ := List.getElem?_of_mem shell.1
  let wire : PositiveWire := ⟨ordinal,LiteralCaptureSupport d,List.range d.requirements.length⟩
  exact ⟨wire, (verify_positive_exact558 cur d wire).mpr ⟨shell,⟨seen,rfl,rfl⟩,ready⟩⟩

/-- C557's unchanged proposition is inhabited by two concrete executable
Boolean checkers on the authored source bundle. This theorem does not
turn the absence of a positive wire into a language rejection. -/
theorem fixed_GD1_goal_holds558 : GD1FixedGoal := by
  refine ⟨verifyPositive558, verifyBadCapture558, ?_⟩
  intro cur d
  exact ⟨fun wire => (verify_positive_exact558 cur d wire).mp,
    verify_positive_complete558 cur d, verify_bad_capture_section558 cur d⟩

end Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557
