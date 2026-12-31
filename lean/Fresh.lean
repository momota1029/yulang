-- Polymorphism, subtyping, scope and recursive dependencies.
import Fresh.Poly
import Fresh.ExtrudeShape
import Fresh.ExtrudeCost
import Fresh.CaptureBounds
import Fresh.CapturedLocal
import Fresh.SccSolver
import Fresh.LinkedBlock
import Fresh.LinkedPlan
import Fresh.Initialization
import Fresh.Binders
import Fresh.ScriptSurface
import Fresh.ModuleScope
import Fresh.Rule
import Fresh.PatternChoice
import Fresh.WeakCalls
import Fresh.TypeAlias
import Fresh.ScriptHandler
import Fresh.ScriptTail
import Fresh.ScriptFair
import Fresh.ScriptCall
import Fresh.ScriptHandlerState
import Fresh.ScriptQueue
import Fresh.Cooperative
import Fresh.TaskLifetime
import Fresh.ScriptConfig
import Fresh.ScriptRows
import Fresh.ScriptRowProducts
import Fresh.ScriptRowDefaults
import Fresh.ScriptCallOmission
import Fresh.FloatMethods
import Fresh.ScriptCallContract
import Fresh.ScriptFieldConflict
import Fresh.ScriptRowSpreads
import Fresh.ScriptRowRecords
import Fresh.ScriptRecordDefault
import Fresh.ScriptPatternDefaults
import Fresh.ScriptRowModules
import Fresh.ScriptRowHandlers
import Fresh.ScriptClauseExamples
import Fresh.ScriptAnnotations
import Fresh.ScriptRowPermissions
import Fresh.ScriptCallbackParents
import Fresh.ScriptRowComposition
import Fresh.ScriptRowStages
import Fresh.ScriptRowProbe
import Fresh.ScriptLayout
import Fresh.ScriptLayoutRun
import Fresh.ScriptLayoutReplay
import Fresh.ScriptListPort
import Fresh.ScriptCenters
import Fresh.ScriptPorts
import Fresh.ScriptFamilyRows
import Fresh.ScriptFamilyHandler
import Fresh.ScriptEcho
import Fresh.ScriptError
import Fresh.ScriptFieldMatch
import Fresh.ScriptFieldJoin
import Fresh.ScriptFieldExamples
import Fresh.ScriptNestedFields
import Fresh.ScriptResumeJoin
import Fresh.ProductCoverage
import Fresh.ProductMatrix
import Fresh.ProductTree
import Fresh.ProductPresence
import Fresh.ScriptNormalArms
import Fresh.ScriptProductArms
import Fresh.ScriptProductOperation
import Fresh.ScriptBooleanCoverage
import Fresh.ScriptPoly
import Fresh.ScriptFormat
import Fresh.ScriptBind
import Fresh.ScriptEscape
import Fresh.ScriptReturn
import Fresh.ScriptReentry
import Fresh.ScriptCapturedCall
import Fresh.ScriptHost
import Fresh.ScriptSequence
import Fresh.ScriptSequenceLeast
import Fresh.ScriptDispatch
import Fresh.LogicRest
import Fresh.ScriptList
import Fresh.ScriptCollect
import Fresh.ScriptListFlow
import Fresh.ScriptListIndex
import Fresh.ScriptIndexRole
import Fresh.ScriptAttachedRole
import Fresh.ScriptMethodBody
import Fresh.ScriptMethodPermission
import Fresh.ScriptMethodRecursion
import Fresh.ScriptRecursiveMember
import Fresh.ScriptPrerequisites
import Fresh.ScriptSiblingEvidence
import Fresh.ScriptRowEquations
import Fresh.ScriptPremiseInputs
import Fresh.ScriptDictionaryDispatch
import Fresh.ScriptReceiverJoin
import Fresh.ScriptReceiverPort
import Fresh.ScriptStageExecution
import Fresh.ScriptDictionaryRows
import Fresh.ScriptArmRows
import Fresh.ScriptIndexResume
import Fresh.ScriptCollectorCheck
import Fresh.ScriptEach
import Fresh.ScriptIteration
import Fresh.ScriptFold
import Fresh.ScriptFoldCheck
import Fresh.ScriptForIn
import Fresh.ScriptStateRows
import Fresh.ScriptListExchange
import Fresh.ScriptLocal
import Fresh.ScriptContext
import Fresh.ScriptContextSource
import Fresh.ScriptContextWindows
import Fresh.ScriptContextCode
import Fresh.ScriptContextRuns
import Fresh.ScriptReply
import Fresh.ScriptCallbackState
import Fresh.ScriptFreshCallback
import Fresh.ScriptPayloadCallback
import Fresh.ScriptCallbackTransfer
import Fresh.ScriptStateSource
import Fresh.ScriptStored
import Fresh.ScriptShared
import Fresh.ScriptAlternatives
import Fresh.ScriptApplication
import Fresh.ScriptSelected
import Fresh.ScriptSelectedLeast
import Fresh.ScriptDisplay
import Fresh.ScriptArithmetic
import Fresh.ScriptOnce
import Fresh.ScriptCollectorIndex
import Fresh.ScriptColumns
import Fresh.ScriptSuffix
import Fresh.ScriptMultiplicity
import Fresh.ScriptShallowClient
import Fresh.ScriptReplaySource
import Fresh.ScriptReplyFold
import Fresh.ScriptShotSource
import Fresh.ScriptArmSource
import Fresh.ScriptGuardSyntax
import Fresh.ScriptOrder
import Fresh.ScriptOrigin
import Fresh.ScriptDependencies
import Fresh.ScriptReferenceInference
import Fresh.ScriptSlice
import Fresh.ScriptReinstall
import Fresh.ScriptTransfer
import Fresh.FlowProgram
import Fresh.FlowShare
import Fresh.ScriptPermission

-- Structural constraints, methods and roles.
import Fresh.IntervalNamedSolver
import Fresh.IntervalProjectionTotal
import Fresh.IntervalPairDirect
import Fresh.IntervalPairIncident
import Fresh.IntervalPairOutputSize
import Fresh.IntervalPairRowCost
import Fresh.IntervalPairShallow
import Fresh.IntervalWhereWitness
import Fresh.IntervalImplDispatch
import Fresh.IntervalImplAttached
import Fresh.EffectMethodScc

-- Shallow handlers, continuations, references and data.
import Fresh.LogicFair
import Fresh.NominalBound
import Fresh.RefInterval
import Fresh.CaseInstances

-- Executable program theorems.
import Fresh.ScalarCallsImage
import Fresh.UnionConsumerProgram
import Fresh.UnionOpenSpine
import Fresh.WeakProgram
import Fresh.UnionIndexBinding
import Fresh.UnionAnnotation
import Fresh.UnionCapturedProgram
import Fresh.UnionProgramBridge
import Fresh.UnionNumericProgram
import Fresh.UnionScript
import Fresh.UnionObserve
import Fresh.UnionScriptJoin
import Fresh.ControlCode
import Fresh.UnionTailFrame
import Fresh.UnionIntegerCase
import Fresh.IntegerCoverageCost
import Fresh.UnionAgain
import Fresh.IntervalNumeric
import Fresh.EffectReplyTyping
import Fresh.EffectRole
import Fresh.RoleDemand
import Fresh.RoleItemMeet
import Fresh.EffectRoleRequirements
import Fresh.EffectRoleCompile
import Fresh.EffectCondition
import Fresh.ConditionStack
import Fresh.ConditionOptional
import Fresh.ScriptArmCondition

/-!
Public proof entry point. Importing this module runs no examples or audits.
For generalized empty lists, computed lists and aliases, see
`Fresh.Weak.end_to_end`. For resolved unary programs start with
`Fresh.Interval.UnionFlow.Returns.Program.end_to_end`. It covers mixed
role and handler chains on recursive producer calls, tagged callers and
private initializers together. The embeddings `Tail.Package.compile_program`
and `Returns.Heads.Source.compile_program` preserve both older inputs.
For the scalar image see `Tail.Package.compatible`. It includes
`Tail.Package.end_to_end` for mixed role and shallow handler selection,
SCC inference and specialization, and shows agreement of both compilers on input keys,
return types and execution after reload. `Module.asPackage` embeds
programs with only local actions.
For unary functions returning tagged values, start with
`Fresh.Interval.UnionFlow.Returns.Heads.Source.end_to_end`. It infers
result heads and all parameter columns from resolved slots, tag layouts
and arm targets. It includes `Returns.Module.end_to_end` after discovery.
`Tail.Package.compatible` also exposes this theorem via `inferred`.
For a generalized enum consumer, `Returns.Consumer.Definition.end_to_end`
adds independent type arguments, a bounded specialization pass and checked
calls to the same recursive image.
For an open alphabet, see `OpenFlow.Variance.principal` for declaration
variance and interval constraints through a generalized call. It shares
`Projection.Storage.principal` with the executable consumer.
`OpenFlow.Boundary.principal` takes resolved weak targets back to the
original construction sites before applying the same call judgement.
`OpenFlow.Builder.function` and `computed` distinguish unary list
builders from values restricted to one shared weak parameter.
The scalar compiler's guarantees are in `Specialize.end_to_end`.
See `Fresh.Interval.UnionFlow.Specialize.never_handled` for fatal exits
and `Fresh.Interval.UnionFlow.Module.verified` for the single-entry compiler.
For the monomorphic scalar image, see `Fresh.Mono.Calls.complete_file`
and `Fresh.Mono.Calls.load_emitted`. The boundaries of the different
source languages are listed in Fresh/Coverage.md.
-/
