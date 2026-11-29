import Yulang.GeneralDeclarativeI65I74SourceSupplyOrigins502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open OpenTail414 (exactExpressionHead496)

def readRigidStep502 : Expr → OriginProbeStep502 → Option Expr
  | .record label payload _,.field expected =>
      if label = expected then some payload else none
  | .variant label payload,.variant expected =>
      if label = expected then some payload else none
  | .primitive tag args,.primitive i =>
      if (exactExpressionHead496 (.primitive tag args)).isSome then args[i]? else none
  | .nominal ctor args,.nominal name i =>
      if ctor = name then args[i]? else none
  | _,_ => none

theorem one_decoded_rigid_step_prepends_its_exact_source_path502
    {rows : List Equation} {root next x : Expr} {step : OriginProbeStep502}
    {path : List OriginProbeStep502}
    (read : readRigidStep502 root step = some next) (rest : OriginProbe502 rows next path x) :
    OriginProbe502 rows root (step :: path) x := by
  cases step <;> cases root <;> try simp only [readRigidStep502] at read <;> try contradiction
  · split at read
    · rename_i labels
      cases labels
      cases Option.some.inj read
      exact .field rest
    · contradiction
  · split at read
    · rename_i labels
      cases labels
      cases Option.some.inj read
      exact .variant rest
    · contradiction
  · split at read
    · rename_i valid
      exact .primitive valid read rest
    · contradiction
  · split at read
    · rename_i names
      cases names
      exact .nominal read rest
    · contradiction

inductive RigidProbeWire502 where
  | equation (ordinal : Nat)
  | visit (step : OriginProbeStep502)

def runRigidProbe502 (rows : List Equation) :
    Expr → List RigidProbeWire502 → Option (List OriginProbeStep502 × Expr)
  | x,[] => some ([],x)
  | .variable name,.equation ordinal :: rest => do
      let row ← rows[ordinal]?
      if row.left = name then runRigidProbe502 rows row.right rest else none
  | _,.equation _ :: _ => none
  | x,.visit step :: rest => do
      let child ← readRigidStep502 x step
      let (path,leaf) ← runRigidProbe502 rows child rest
      pure (step :: path,leaf)

theorem finite_rigid_probe_reads_only_its_actual_rows_and_subexpressions502
    {rows : List Equation} {root leaf : Expr} {path : List OriginProbeStep502}
    {wire : List RigidProbeWire502} (ran : runRigidProbe502 rows root wire = some (path,leaf)) :
    OriginProbe502 rows root path leaf := by
  induction wire generalizing root path leaf with
  | nil =>
    have same := Option.some.inj ran
    cases same
    exact .here
  | cons first rest ih =>
    cases first with
    | equation idx =>
      cases root <;> try simp [runRigidProbe502] at ran
      case «variable» name =>
        cases actual : rows[idx]? with
        | none => simp [actual] at ran
        | some row =>
          rcases row with ⟨left,right⟩
          by_cases same : left = name
          · subst left
            have tail : runRigidProbe502 rows right rest = some (path,leaf) := by
              simpa [runRigidProbe502,actual] using ran
            exact .chase (List.mem_of_getElem? actual) (ih tail)
          · simp [actual,same] at ran
    | visit step =>
      cases child : readRigidStep502 root step with
      | none => simp [runRigidProbe502,child] at ran
      | some next =>
        cases tail : runRigidProbe502 rows next rest with
        | none => simp [runRigidProbe502,child,tail] at ran
        | some pair =>
          obtain ⟨direct,found⟩ := pair
          have same : (step :: direct,found) = (path,leaf) := by
            simpa [runRigidProbe502,child,tail] using ran
          cases same
          exact one_decoded_rigid_step_prepends_its_exact_source_path502 child (ih tail)

theorem every_independent_rigid_source_path_has_a_finite_ordinal_wire502
    {rows : List Equation} {root leaf : Expr} {path : List OriginProbeStep502}
    (meaning : OriginProbe502 rows root path leaf) :
    ∃ wire, runRigidProbe502 rows root wire = some (path,leaf) := by
  induction meaning with
  | here => exact ⟨[],rfl⟩
  | chase there _ later =>
    obtain ⟨ordinal,atIndex⟩ := List.getElem?_of_mem there
    obtain ⟨wire,ran⟩ := later
    exact ⟨.equation ordinal :: wire,by simp [runRigidProbe502,atIndex,ran]⟩
  | @field field path x label tail _ later =>
    obtain ⟨wire,ran⟩ := later
    exact ⟨.visit (.field label) :: wire,by simp [runRigidProbe502,readRigidStep502,ran]⟩
  | @variant field path x label _ later =>
    obtain ⟨wire,ran⟩ := later
    exact ⟨.visit (.variant label) :: wire,by simp [runRigidProbe502,readRigidStep502,ran]⟩
  | @primitive tag args i arg path x valid atArg _ later =>
    obtain ⟨wire,ran⟩ := later
    exact ⟨.visit (.primitive i) :: wire,by simp [runRigidProbe502,readRigidStep502,valid,atArg,ran]⟩
  | @nominal args i arg path x name atArg _ later =>
    obtain ⟨wire,ran⟩ := later
    exact ⟨.visit (.nominal name i) :: wire,by simp [runRigidProbe502,readRigidStep502,atArg,ran]⟩

theorem original_rigid_source_path_iff_its_finite_ordinal_decoder502
    (rows : List Equation) (root leaf : Expr) (path : List OriginProbeStep502) :
    OriginProbe502 rows root path leaf ↔
      ∃ wire, runRigidProbe502 rows root wire = some (path,leaf) :=
  ⟨every_independent_rigid_source_path_has_a_finite_ordinal_wire502,
    fun ⟨_,ready⟩ => finite_rigid_probe_reads_only_its_actual_rows_and_subexpressions502 ready⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
