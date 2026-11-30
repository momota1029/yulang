import Yulang.GeneralDeclarativeI65I74G19Goal533
import Yulang.GeneralDeclarativeWitnessCompiler350

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 11000
set_option maxHeartbeats 2600000
namespace Yulang.MergedChild533.TernaryLiteral
open GeneralDeclarativeI65
open GeneralDeclarativeI65.I72
open GeneralDeclarativeI65.I72.MergedOutput439 (intCode tickCode)
open GeneralDeclarations (Declaration Clause)
open GeneralDeclarativeHead320 (Equation Read)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessDeclaredState357 (point authoredRegistry)
open GeneralSourceMetadataRows291 (Row interpretation)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile)
open GeneralDeclarativeWitnessCompiler350 (Context Finished preparation whereBatch placed execute)
open GeneralNominalCenteredHeadMatExpressions (Expr)

def three : List GeneralDeclarationPatterns.Pattern := [.var 8,.var 9,.var 10]
def typedInt := GeneralDeclarationPatterns.Pattern.app 21 []
def namedInt : GeneralDeclarations.Equation := ⟨70,6,typedInt⟩
def namedTick : GeneralDeclarations.Equation := ⟨71,6,.variant 0 typedInt⟩
def left : Clause := ⟨210,13,three,[namedInt]⟩
def right : Clause := ⟨211,13,three,[namedTick]⟩
def empty : Clause := ⟨212,13,three,[]⟩
def parent : Declaration := ⟨40,11,three.map (fun p => .app 20 [p]),[left,right,empty],[],[]⟩
def firstCandidate : Declaration := ⟨41,13,three,[],[namedInt],[]⟩
def rivalCandidate : Declaration := ⟨42,13,three,[],[namedTick],[]⟩

def inputBundle (rival : Bool) : InputBundle :=
  let rows : List Row := [⟨20,some ⟨[.type],20⟩,.invariant⟩,
                          ⟨21,some ⟨[],21⟩,.primitive (.scalar .int)⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨1,[⟨11,3,[]⟩,⟨13,3,[(6,none)]⟩]⟩,
    if rival then [parent,firstCandidate,rivalCandidate] else [parent,firstCandidate]⟩

def varianceSource : Source 0 0 0 := ⟨[],Fin.elim0,Fin.elim0⟩
def environment? (rival : Bool) : Option Environment := do
  let g ← compile varianceSource
  let b ← GeneralSourceMetadataBareBundle291.compile (inputBundle rival)
  return ⟨0,0,0,varianceSource,g,b⟩
def environment (rival : Bool) : Environment :=
  (environment? rival).get (by cases rival <;> decide +kernel)

def outerA : Equation := ⟨10,.nominal 20 [.variable 11]⟩
def outerB : Equation := ⟨20,.nominal 20 [.variable 22]⟩
def outerC : Equation := ⟨30,.nominal 20 [.variable 33]⟩
def leftFact : Equation := ⟨51,intCode⟩
def rightFact : Equation := ⟨52,tickCode⟩
def raw0 : GeneralDeclarativeHead320.State := ⟨⟨[],[]⟩,[outerA,outerB,outerC]⟩

def root : GeneralDeclarativeI65.Request := ⟨[500],⟨11,[point 10,point 20,point 30],[]⟩⟩
def originalArgs : List Capture := [point 11,point 22,point 33]
def leftRequest : GeneralDeclarativeI65.Request := ⟨[500,0],⟨13,originalArgs,[⟨6,51⟩]⟩⟩
def rightRequest : GeneralDeclarativeI65.Request := ⟨[500,1],⟨13,originalArgs,[⟨6,52⟩]⟩⟩
def emptyRequest : GeneralDeclarativeI65.Request := ⟨[500,2],⟨13,originalArgs,[]⟩⟩
def sourceInput (n : Nat) : Capture :=
  if n = 8 then point 11 else if n = 9 then point 22 else point 33
def target (c : Clause) (_ : Nat) : Nat := if c.id = left.id then 51 else 52

def compileContext (rival : Bool) : Context :=
  ⟨GeneralSourceMetadataBundle291.registry (environment rival).source,
    interpretation (environment rival).source.snapshot,root.demand,parent,raw0,[],[],sourceInput,target⟩

def prepared (rival : Bool) :=
  (preparation (compileContext rival)).get (by cases rival <;> decide +kernel)

def compiled (rival : Bool) : Finished :=
  (execute (compileContext rival)).get (by cases rival <;> decide +kernel)

def core (rival : Bool) : GeneralDeclarativeI65.State :=
  ⟨⟨environment rival,(compiled rival).state,[]⟩,
   List.replicate 20 [] ++ [[⟨.value,.invariant⟩]],[],[]⟩

def state (rival : Bool) : I72.State := ⟨core rival,⟨fun _ _ _ _ => none⟩⟩
def pre (rival : Bool) : FullState := liftState (state rival)

def frame (rival : Bool) : AuthoredBodyFrame393 (core rival) root :=
  ⟨0,parent,by cases rival <;> decide +kernel,by cases rival <;> decide +kernel,
    placed (compileContext rival) (prepared rival).2,sourceInput⟩

theorem old_compiler_emits_both_written_conflicting_equations_and_keeps_empty_child533
    (rival : Bool) :
    whereBatch (compileContext rival) (prepared rival).2 = some [leftFact,rightFact] ∧
    (compiled rival).fixed = [] ∧
    children root (compiled rival).kids = [leftRequest,rightRequest,emptyRequest] ∧
    frameWhereKids400 (frame rival) = [leftRequest,rightRequest,emptyRequest] ∧
    (core rival).current.ordinary.equations = [outerA,outerB,outerC,leftFact,rightFact] := by
  cases rival <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem matchedRootRead
    (b : Bool) (name lower upper : Nat) (writtenCapture : sourceInput name = point upper)
    (fact : (⟨lower,.nominal 20 [.variable upper]⟩ : Equation) ∈ (core b).current.ordinary.equations) :
    Read (core b).current.ordinary sourceInput .actual lower (.nominal 20 [.variable name]) := by
  have atValue : Read (core b).current.ordinary sourceInput .actual upper (.variable name) := by
    apply Read.capture
    · rw [writtenCapture]; exact Bound.refl _
    · rw [writtenCapture]; exact Bound.refl _
  exact Read.nominal (n := 1) (fun _ => upper) (fun _ => .variable name) fact (fun _ => atValue)

def rootHead (rival : Bool) : SourceHead (core rival) root (frame rival).decl :=
  .ordered sourceInput (.cons (.ordinary
    ⟨⟨.refl _,.refl _⟩,.nominal 20 [.variable 8],rfl,
      .direct (.structural (matchedRootRead rival 8 10 11 rfl (by cases rival <;> decide +kernel)))⟩)
    (.cons (.ordinary
    ⟨⟨.refl _,.refl _⟩,.nominal 20 [.variable 9],rfl,
      .direct (.structural (matchedRootRead rival 9 20 22 rfl (by cases rival <;> decide +kernel)))⟩)
    (.cons (.ordinary
    ⟨⟨.refl _,.refl _⟩,.nominal 20 [.variable 10],rfl,
      .direct (.structural (matchedRootRead rival 10 30 33 rfl (by cases rival <;> decide +kernel)))⟩) .nil)))

end Yulang.MergedChild533.TernaryLiteral
