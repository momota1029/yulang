#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -f "$out/Fresh.olean" "$out"/Fresh/*.olean "$out"/Yulang/*.olean "$out/mono.jsonl"; rmdir "$out/Fresh" "$out/Yulang" "$out"' EXIT
mkdir "$out/Fresh" "$out/Yulang"
export LEAN_PATH="$out"
# Rebuild the structural comparison and regular scheme solver from source.
for module in Types StructuralBase StructuralCut Inference Effects Directed \
  EffectInference RowInference SignedStructural StructuralDecisions \
  RegularValueTypes FiniteWorklist StructuralRowResolution ValueBounds \
  ValueBoundElimination ValueUpperBounds ValueBoundSchemes LayerBoundTemplates \
  FiniteHorn NestedValueSolver RigidValueLayers RegularNestedModels \
  RegularValueCoalescing RegularSchemeInference \
  Horn FiniteReachability Casts CastGraph Methods MethodResolution \
  LiteralCasts NominalConstructions DirectedBounds PureCasts NominalConstructionRuntime \
  SignatureRequests LoopEffects NominalListViews ErrorEffects NominalListIndex; do
  lean --trust=0 -o "$out/Yulang/$module.olean" "Yulang/$module.lean"
done
for module in Inference Search Scheme Compress Transport Bound Reference Refine Pass Progress Limit Cycle Decide Solver Qualified Companion Flow Dispatch Chain Deferred Associated Resolve Recursive Feedback Horn Components Split Union Bounds Regroup UnionInference Settlement Parameter Poly Extrude ExtrudeShape ExtrudeCost Capture CaptureLet CaptureBounds CapturedMethod CapturedLet CapturedLocal RecBlock SccGeneralize SccCapture RefineWitness BlockPass BlockBound BlockCycle BlockSolver SccSolver BodyBounds BodySource BodyTyping BodyBlock BodySolver LinkedTyping LinkedOrder LinkedModel LinkedScheme LinkedSolver LinkedStep LinkedBlock LinkedStage LinkedPlan \
  Interval IntervalRules IntervalGraph IntervalState IntervalChild IntervalBuild IntervalModel \
  IntervalSolver IntervalBounds IntervalNamed IntervalNamedSolver \
  IntervalRigid IntervalDemand IntervalRigidModel IntervalRigidSolver IntervalRigidBounds \
  IntervalPairState IntervalPairTask IntervalPairBuild IntervalPairHeight IntervalPairPeel \
  IntervalPairFact IntervalPairLogic IntervalPairWork IntervalPairClosure \
  IntervalPairSolver IntervalPairCost IntervalPairDepthCost \
  IntervalPairRows IntervalPairRowGraph IntervalPairRowCost IntervalPairIncident \
  IntervalPairDirect IntervalPairShallow \
  IntervalUnroll IntervalMemoWalk IntervalMemoScan IntervalMemoSolver \
  IntervalMemoVisitCost IntervalMemoCost IntervalPolicy \
  IntervalMemoReady IntervalMemoCover IntervalMemoLeast IntervalMemoWitness IntervalMemoTable \
  IntervalPairTogether IntervalPairSubset IntervalPairSuperset IntervalPairWitness \
  IntervalCenter IntervalCenterSolver IntervalView IntervalReport \
  IntervalScope IntervalLetTyping IntervalLetScheme IntervalLetBounds IntervalLetGenerate \
  IntervalLetSolver IntervalLetUses IntervalLetContext \
  IntervalSpecialize \
  IntervalStack IntervalRows IntervalIndexedStep IntervalIndexedBound IntervalIndexed \
  IntervalProjection IntervalProjectionCost IntervalProjectionScan IntervalProjectionTotal \
  IntervalPairTable IntervalPairFrame IntervalPairPath IntervalPairPathCost IntervalPairOutputSize \
  IntervalMethod IntervalMethodChoice IntervalMethodModel \
  IntervalMethodGraph IntervalMethodExport IntervalMethodScc IntervalMethodSchedule \
  IntervalMethodLet IntervalMethodTerminal IntervalMethodUse \
  IntervalComponents IntervalComponentTyping IntervalComponentScheme IntervalComponentBuild \
  IntervalComponentOrder IntervalComponentAmbient IntervalComponentSolver IntervalAmbientSize \
  IntervalComponentSource IntervalComponentDispatch \
  IntervalComponentInference IntervalComponentUse IntervalComponentLet \
  IntervalCache IntervalCacheGrowth IntervalCacheReady IntervalReceiver IntervalWave \
  IntervalOnlineStage IntervalOnlineRun IntervalOnlinePlan IntervalOnlineTyping \
  IntervalOnlineSafety IntervalOnlineSolver IntervalIsolated \
  IntervalProbeRename IntervalProbe IntervalProbeIndex IntervalProbeBatch IntervalProbeRun IntervalProbeCost \
  IntervalRoleResult IntervalDeferred IntervalSettle IntervalQualifiedCache IntervalSelection \
  IntervalRoleSlots IntervalRoleCatalog IntervalRoleEvidence \
  IntervalAlternatives IntervalQualifiedScheme IntervalQualifiedBuild IntervalQualifiedSolver \
  IntervalFamilyLet IntervalQualifiedLet IntervalQualifiedSafety \
  IntervalRoleSharing IntervalRoleTyping IntervalRoleTransport IntervalRoleBindings \
  IntervalRoleDirect IntervalRoleSolver \
  IntervalWhereStack IntervalWhereWalk IntervalWhereTable IntervalWhereLoop \
  IntervalWhereSize IntervalWhereMatch IntervalWhereRule IntervalWhereRegistry \
  IntervalWhereResolve IntervalWherePrefix IntervalWhereAnalysis IntervalWhereWitness \
  IntervalWhereCatalog IntervalWhereSolver \
  IntervalUniversal IntervalUniversalSolver IntervalUniversalTyping IntervalUniversalNames \
  IntervalUnifyStep IntervalUnifyReduce IntervalUnify \
  IntervalImplLayout IntervalImplSignature IntervalImplOutputs IntervalImplSpecialize \
  IntervalImplDictionary IntervalImplDispatch \
  IntervalRankTwo IntervalRankTwoUse \
  EffectOrigin EffectTrace EffectTransport EffectCast \
  EffectDemand EffectIntervals EffectSyntax \
  EffectEval EffectCorrect EffectVisibility \
  EffectLocal EffectHygiene EffectResidual \
  EffectChecked EffectBoundary EffectEscape EffectActivation \
  EffectParents EffectOpen EffectSubtract EffectShared \
  EffectCorrelation EffectState EffectContracts EffectSummary EffectPlan \
  EffectLambda EffectSource EffectInference EffectPropagation \
  EffectSnapshot EffectBlock EffectMethodRow EffectMethodSelect EffectMethodExact \
  EffectMethodCall EffectMethodWork EffectMethodWave EffectMethodOrder \
  EffectMethodGround EffectMethodScc EffectStorage EffectCellSolver \
  EffectStateHandler EffectStateRun EffectStateCheck EffectStateAction EffectStateSafety \
  EffectClient EffectEchoTerm EffectEchoRank EffectEchoTrace EffectEchoClient \
  EffectPayload EffectPayloadExact EffectPayloadValues \
  EffectPayloadPlan EffectPayloadLambda EffectEndo EffectPayloadSource \
  EffectPayloadSolver EffectPayloadSafety EffectEchoSolver EffectEchoSafety \
  EffectTwiceRank EffectTwiceTrace EffectTwiceSource EffectTwiceCheck \
  EffectTwiceSteps EffectTwiceBatch EffectTwiceSolver EffectTwiceSafety \
  EffectArmScope EffectArmBody EffectArmPort EffectArmRows EffectArmEffect \
  EffectRoute EffectRouteArm EffectRouteRun EffectRouteFlow EffectRouteSource \
  EffectRoutePlan EffectRouteEval EffectRouteSolver EffectRouteSafety \
  EffectRouteChecked EffectRouteResidual \
  EffectShallowCall EffectShallowPort EffectShallowResult \
  EffectShallowCheck EffectShallowSafety EffectShallowEvent \
  EffectShallowStack EffectShallowArms EffectShallowRuntime \
  EffectParametric EffectEliminate EffectArmConstraints EffectOuterConstraints \
  EffectShallowSolve EffectShallowQuery EffectShallowRows EffectShallowReport \
  EffectShallowSound EffectShallowDraft EffectShallowScheme EffectShallowCompose \
  EffectArmPattern EffectArmCoverage EffectArmCode EffectArmExpr EffectArmSelect \
  EffectCaseArms EffectCaseReturn EffectCatchArms EffectCatchRun EffectCatchInfer \
  EffectCaseData EffectCaseSyntax EffectCaseOrder EffectCaseFlag \
  EffectCasePrincipal EffectCaseBridge EffectCaseStatic \
  EffectMachine EffectMachineTrace EffectMachineEnv EffectMachineArms EffectMachineCompile \
  EffectStackWindow EffectStackDeck EffectStackState EffectStackStep \
  EffectStackExact EffectStackRun EffectStackCost EffectStackJump \
  EffectOpenVariant EffectOpenEffects EffectOpenPlan EffectOpenBuild \
  EffectOpenArms EffectOpenCatch EffectOpenSyntax EffectOpenGrowth \
  EffectOpenReduce EffectOpenFields EffectOpenLimit EffectOpenBounds \
  EffectOpenUse EffectOpenSystem EffectOpenSolve EffectOpenId EffectOpenRest EffectOpenSubst \
  EffectRecGraph EffectRecCompile EffectRecClosed EffectRecLeast \
  EffectRecForm EffectRecBounds EffectRecPattern EffectRecLower \
  EffectRecDemand EffectRecDecide EffectRecSolve EffectRecPlan EffectRecFinite \
  EffectRecStructural EffectRecTarget EffectRecCollect EffectRecInterval \
  EffectRecSlice EffectRecBlock EffectRecFields EffectRecChain \
  EffectNestedNeed EffectNestedReach EffectNestedBatch EffectNestedModel \
  EffectNestedPrincipal EffectNestedPlan EffectNestedLater EffectNestedCycle EffectNestedMerge \
  EffectArgsRecord EffectArgsLookup EffectArgsPattern EffectArgsCall \
  EffectArgsPrepare EffectArgsApply EffectArgsSupply EffectArgsInfer EffectArgsRefine \
  EffectArgsEval EffectArgsDefault EffectArgsSafety EffectArgsEquiv EffectArgsResume \
  EffectFromBuild EffectFromTerm EffectFromRecord EffectFromArguments \
  EffectFromSlots EffectFromFunction EffectFromProgram EffectFromPrincipal \
  EffectFromArity EffectFromSeparate EffectFromCombine EffectFromChain \
  EffectFromTogether EffectFromSolve EffectFromValue EffectFromEvaluate \
  EffectFromSpreads EffectFromActuals EffectFromBinding EffectFromSafety \
  EffectFromOmission EffectFromPacking EffectFromNamed \
  EffectFromClosure EffectFromResidual EffectFromCapture EffectFromScope \
  EffectFromSteps EffectFromContinue EffectFromFlow EffectFromInferred \
  EffectFromLimit EffectFromReturn EffectFromOnce \
  EffectDefaultTree EffectDefaultSyntax EffectDefaultExpression EffectDefaultEffects \
  EffectDefaultCapture EffectDefaultSafety EffectDefaultTrace EffectDefaultJudgment \
  EffectDefaultPrincipal EffectPolySyntax EffectPolyRuntime EffectPolyDeclare \
  EffectPolyCall EffectPolySequence EffectPolyCompile EffectPolyLower \
  EffectPolySettled EffectPolyInfer EffectPolyTotal EffectJointClosed \
  EffectJointShape EffectJointRows EffectJointTrace EffectJointBound \
  EffectJointExecution EffectJointHandler EffectJointJudgment EffectJointPrincipal \
  EffectJointSafety EffectJointOrigin EffectJointBridge EffectJointPolicy \
  EffectJointContract EffectJointPure \
  EffectLinkSyntax EffectLinkOutcome EffectLinkDeclare EffectLinkRoutes \
  EffectLinkExecution EffectLinkCompile EffectLinkExact EffectLinkLower \
  EffectLinkInfer EffectLinkPrincipal EffectLinkFrozen EffectLinkPrune IntervalPairQuery \
  EffectLinkPruneBlock EffectLinkSafety EffectLinkContract EffectLinkEmbedUses \
  EffectLinkEmbed EffectLinkRecValue EffectLinkRecBody EffectLinkRecCalls \
  EffectLinkRecEval EffectLinkRecExport EffectLinkRecProgram EffectLinkRecDepth \
  EffectLinkRecStable EffectLinkRecTyping EffectLinkRecCheck EffectLinkRecSource \
  EffectLinkConservative \
  MonoIndex MonoListing MonoRoute MonoCode MonoSelect MonoOwner MonoAssemble \
  MonoTargets MonoSimulation MonoEntry MonoClient MonoOutput MonoCost \
  MonoCostBound MonoCostSize MonoSearch MonoSearchCost MonoCompile MonoLinks \
  MonoImage MonoMachine MonoRelocate MonoDense MonoExecutable \
  ScalarFacts ScalarProfiles ScalarIndependent ScalarPrediction ScalarDecision ScalarBound ScalarCompiler \
  ScalarLocal ScalarClient ScalarFeasible ScalarSelect ScalarWork ScalarImage ScalarExecute \
  ScalarNeeds ScalarBackward ScalarFirst ScalarForward ScalarTwoPass ScalarTwoPassCost \
  ScalarCandidate ScalarFast ScalarCompactRoute ScalarCompact \
  ScalarCalls ScalarCallsCompile ScalarCallsRun ScalarCallsCost ScalarCallsImage \
  UnionReach UnionInterval UnionBatch \
  EffectMethodChain UnionAction UnionExpr UnionGroup UnionSafe UnionCode \
  UnionSchedule UnionLaws UnionCost UnionProgram UnionOrder \
  NativeLoop NativeDrive NativeExports \
  NativeArm NativeReplay NativeCombined LogicSplit LogicFair LogicMachine LogicTotal \
  EscapeInference EscapeSafety EscapeMachine EscapeReplay EscapeCall EscapeDrive EscapePaths EscapeCompile EscapeBound \
  NominalLayout NominalDemand NominalInput NominalCase NominalValue NominalSafety \
  NominalMachine NominalCompile NominalBound \
  RigidRow RefField RefInterval FieldProjection FieldScalar \
  ShallowFold FoldCode FoldLocal FoldImage Fatal UnionFatal \
  UnionSpecialize UnionSimulation UnionInstances UnionInstanceRun \
  UnionInstanceExact UnionInstanceSize UnionMono UnionSharing UnionHandlerTape UnionBodyTape UnionPacked \
  UnionTail UnionTailResolve UnionTailCompile UnionTailTyping UnionTailRun UnionTailProgram \
  CaseMessage CaseTable CaseImage CaseBundle CaseDynamic CaseInstances; do
  lean --trust=0 -o "$out/Fresh/$module.olean" "Fresh/$module.lean"
done
lean --trust=0 -o "$out/Fresh.olean" Fresh.lean
lean --trust=0 Fresh/Audit.lean
if [ "${1-}" = "--rust" ] || [ "${1-}" = "--jit" ]; then
  lean --trust=0 -o "$out/Fresh/IntervalExport.olean" Fresh/IntervalExport.lean
  lean --trust=0 -o "$out/Fresh/RecursiveExport.olean" Fresh/RecursiveExport.lean
  lean --trust=0 --run RunInterval.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --example check_interval < "$out/mono.jsonl"
  lean --trust=0 --run RunMethods.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --example check_methods < "$out/mono.jsonl"
  lean --trust=0 -o "$out/Fresh/HandlerExport.olean" Fresh/HandlerExport.lean
  lean --trust=0 --run RunHandlers.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --example check_handlers < "$out/mono.jsonl"
  lean --trust=0 --run RunMono.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  if [ "$1" = "--jit" ]; then
    cargo run --locked --quiet -p yu-core --features jit --example check_mono < "$out/mono.jsonl"
  else
    cargo run --locked --quiet -p yu-core --example check_mono < "$out/mono.jsonl"
  fi
  lean --trust=0 --run RunLogic.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  if [ "$1" = "--jit" ]; then
    cargo run --locked --quiet -p yu-core --features jit --example check_logic < "$out/mono.jsonl"
  else
    cargo run --locked --quiet -p yu-core --example check_logic < "$out/mono.jsonl"
  fi
  lean --trust=0 -o "$out/Fresh/CallExport.olean" Fresh/CallExport.lean
  lean --trust=0 --run RunCalls.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --example check_calls < "$out/mono.jsonl"
  lean --trust=0 --run RunNominal.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --example check_calls -- nominal < "$out/mono.jsonl"
  lean --trust=0 --run RunFields.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --example check_fields < "$out/mono.jsonl"
  lean --trust=0 --run RunLocal.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  features=syntax
  if [ "$1" = "--jit" ]; then features=syntax,jit; fi
  cargo run --locked --quiet -p yu-core --features "$features" --example run_local -- --check < "$out/mono.jsonl"
  lean --trust=0 --run RunFatal.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_local -- --check-fatal < "$out/mono.jsonl"
  lean --trust=0 -o "$out/Fresh/CaseExport.olean" Fresh/CaseExport.lean
  lean --trust=0 --run RunCases.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_cases -- --check < "$out/mono.jsonl"
  lean --trust=0 --run RunDynamic.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_dynamic -- --check < "$out/mono.jsonl"
  lean --trust=0 --run RunInstances.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_dynamic -- --check-instances < "$out/mono.jsonl"
  lean --trust=0 --run RunScalar.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_scalar -- --check < "$out/mono.jsonl"
  lean --trust=0 --run RunUnion.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_program -- --check < "$out/mono.jsonl"
fi
