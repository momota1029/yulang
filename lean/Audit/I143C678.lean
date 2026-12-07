import Yulang.I143ResolvedCoreResume678
import Yulang.I143PairVariance678
import Yulang.I143ClauseRecovery678

namespace Yulang.I143.C678.Audit

open Yulang.I142.C677 (Input Declarative infer declaredContext declaredSignatures raw)
open Yulang.I141.C675 (Resolved Outcome)
open Core.PresenceGeneration (Comp CompTerm extend)
open CommonEffectRequestGeneration (Computation Declaration)
open CommonEffectRecursiveSource (Typing Binding BindingTyping Expr SemanticSignature)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

private def echo : Declaration Empty :=
  ⟨1,31,[],.var (.inr 0),.var (.inr 0)⟩

private def echoInput : Input 1 := ⟨[echo], [], .handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.app (.var 1) (.var 0))⟩

private def echoRejected : Input 1 := ⟨[echo], [], .handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.app (.lit .int) (.var 0))⟩

#guard (infer echoInput).residual.isSome
#guard (infer echoInput).alternatives.isEmpty
#guard (resume echoInput).alternatives.length == 1
#guard match resume echoRejected with
  | .rejected => true
  | _ => false

private def echoSignature := CommonEffectDeclarationInterpretation.interpret Empty.elim echo
private def echoRow : Common.Row := (CommonSignedRows.commonAlgebra 1).head 31
private def boolOutput : Computation := (.base .bool, echoRow)

private theorem compRefl (c : Computation) : Comp.le Common.model c c :=
  ⟨Common.subtype_refl _, Common.rowLe_refl _⟩

/-- Independent source derivation, not borrowed from the actual solver. -/
theorem echo_declared : Declarative echoInput boolOutput := by
  change Typing [echoSignature] [] _ boolOutput
  refine .handler (signature := echoSignature) (input := boolOutput)
    (returned := Comp.pure Common.model (.base .bool))
    (operated := fun _ => boolOutput) rfl rfl ?_ ?_ ?_ ?_ ?_
  · refine .request (signature := echoSignature) (locals := fun _ => .base .bool)
      (payloadRow := Common.rowEmpty) rfl (.lit (compRefl _)) (Common.subtype_refl _) ?_
    intro occurrence membership
    rcases membership with impossible | present | impossible
    · exact impossible.elim
    · exact present
    · exact impossible.elim
  · exact .var rfl (.mono (compRefl _))
  · intro locals
    refine .app (a := Comp.pure Common.model (echoSignature.output locals))
      (b := boolOutput) (ef := Common.rowEmpty) (.var rfl (.mono (compRefl _)))
      (.var rfl (.mono (compRefl _))) ?_
    exact ⟨Common.subtype_refl _, fun _ h => h.elim False.elim id⟩
  · intro _
    exact (CommonEffectUniversalArms.union_le_iff _ _ _).mpr
      ⟨Common.subtype_refl _, Common.subtype_refl _⟩
  · intro _ occurrence membership
    rcases membership with residual | empty | arm
    · exact residual.1
    · exact empty.elim
    · exact arm

private def flip : Declaration Empty := ⟨0,19,[],.base .unit,.base .bool⟩
private def other : Declaration Empty := ⟨0,23,[],.base .unit,.base .bool⟩

private def stripBody (s : Resolved 1) : Resolved 1 := .handler (.only [19]) 0 s (.var 0) (.lit .bool)
private def strip : Input 1 :=
  ⟨[flip], [⟨.base .bool,[19]⟩,⟨.base .bool,[]⟩], stripBody (.var 0)⟩
private def strip2 : Input 1 :=
  ⟨[flip], [⟨.base .bool,[19]⟩,⟨.base .bool,[]⟩],
    stripBody (.branch (.var 1) (.var 0) (.var 0))⟩

#guard !(resume strip).alternatives.isEmpty
#guard !(resume strip2).alternatives.isEmpty

private theorem mono_var_iff {sigs : List SemanticSignature} {Γ : List (Binding scopes)}
    {n : Nat} {b c : Computation} (lookup : Γ[n]? = some (.mono b)) :
    Typing sigs Γ (.var n) c ↔ Comp.le Common.model b c := by
  rw [Typing.var_iff]
  simp only [CommonEffectRecursiveSource.BindingLookup, lookup, Option.some.injEq]
  constructor
  · rintro ⟨binding, rfl, typed⟩
    exact (BindingTyping.mono_iff _ _ _).mp typed
  · intro sub
    exact ⟨_,rfl,.mono sub⟩

private theorem same_branch {sigs : List SemanticSignature} {Γ : List (Binding scopes)}
    (b : Computation) (act : Γ[0]? = some (.mono b))
    (cond : Γ[1]? = some (.mono (Comp.pure Common.model (.base .bool)))) (out : Computation) :
    Typing sigs Γ (.branch (.var 1) (.var 0) (.var 0)) out ↔ Typing sigs Γ (.var 0) out := by
  rw [Typing.branch_iff, mono_var_iff act]
  constructor
  · rintro ⟨eg,x,y,hcond,hx,hy,hout⟩
    have sub := (mono_var_iff act).mp hx
    have houtTy := (CommonEffectUniversalArms.union_le_iff x.1 y.1 out.1).mp hout.1
    exact ⟨Common.subtype_trans sub.1 houtTy.1,
      Common.rowLe_trans sub.2 (fun head hx' => hout.2 head (.inr (.inl hx')))⟩
  · intro sub
    refine ⟨Common.rowEmpty,b,b,(mono_var_iff cond).mpr (compRefl _),
      (mono_var_iff act).mpr (compRefl _),(mono_var_iff act).mpr (compRefl _),?_⟩
    refine ⟨(CommonEffectUniversalArms.union_le_iff b.1 b.1 out.1).mpr ⟨sub.1,sub.1⟩,?_⟩
    intro head h
    exact h.elim False.elim (fun t => t.elim (sub.2 head) (sub.2 head))

/-- Equality of the actual generated model sets for the pure-condition,
concrete action-annotation pair. Neither formula need actually defer. -/
theorem strip_models_eq : SameResidual (raw strip) (raw strip2) := by
  intro out
  rw [Yulang.I142.C677.raw_models_exact142, Yulang.I142.C677.raw_models_exact142]
  change Typing (declaredSignatures strip) (declaredContext strip)
    (Expr.handler _ _ (.var 0) (.var 0) (.lit .bool)) out ↔
    Typing (declaredSignatures strip) (declaredContext strip)
      (Expr.handler _ _ (.branch (.var 1) (.var 0) (.var 0)) (.var 0) (.lit .bool)) out
  rw [Typing.handler_iff, Typing.handler_iff]
  simp only [same_branch _ (by rfl : (declaredContext strip)[0]? = some (.mono _))
    (by rfl : (declaredContext strip)[1]? = some (.mono (Comp.pure Common.model (.base .bool))))]

private def one : Input 1 := ⟨[flip], [], .lam (.lit .int)⟩
#guard !(resume one).alternatives.isEmpty

private def oneBase : Computation :=
  Comp.pure Common.model (Comp.arrow Common.model (Comp.pure Common.model (.base .unit))
    (Comp.pure Common.model (.base .int)))

private def oneWide : Computation := (oneBase.1, (CommonSignedRows.commonAlgebra 1).head 19)

theorem one_immediate_weakening : Declarative one oneBase ∧
    Declarative one oneWide ∧ Comp.le Common.model oneBase oneWide := by
  have weak : Comp.le Common.model oneBase oneWide :=
    ⟨Common.subtype_refl _, Common.rowEmpty_le _⟩
  exact ⟨.lam (.lit (compRefl _)) (compRefl _), .lam (.lit (compRefl _)) weak, weak⟩


private def mixedPair : Input 1 := ⟨[echo], [], .handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.pair (.var 0) (.var 1))⟩

private def mixedResult : Computation := (.top, echoRow)

#guard (infer mixedPair).residual.isSome
#guard (resume mixedPair).residual.isSome
#guard (resume mixedPair).alternatives.isEmpty

/-- The arm exposes the same rigid argument positively in the first
coordinate and negatively in the continuation input. This is a genuine
admitted typing, not an arbitrary unsatisfiable residual. -/
theorem mixed_pair_declared : Declarative mixedPair mixedResult := by
  change Typing [echoSignature] [] _ mixedResult
  let continuation (locals : Fin echoSignature.locals → Common.Ty) :=
    Comp.arrow Common.model (Comp.pure Common.model (echoSignature.output locals)) boolOutput
  let armResult (locals : Fin echoSignature.locals → Common.Ty) : Computation :=
    Comp.pure Common.model (Common.model.pair (echoSignature.input locals) (continuation locals))
  refine .handler (signature := echoSignature) (input := boolOutput)
    (returned := Comp.pure Common.model (.base .bool)) (operated := armResult)
    rfl rfl ?_ ?_ ?_ ?_ ?_
  · refine .request (signature := echoSignature) (locals := fun _ => .base .bool)
      (payloadRow := Common.rowEmpty) rfl (.lit (compRefl _)) (Common.subtype_refl _) ?_
    intro occurrence membership
    rcases membership with impossible | present | impossible
    · exact impossible.elim
    · exact present
    · exact impossible.elim
  · exact .var rfl (.mono (compRefl _))
  · intro locals
    refine .pair (a := Comp.pure Common.model (echoSignature.input locals))
      (b := Comp.pure Common.model (continuation locals))
      (.var rfl (.mono (compRefl _))) (.var rfl (.mono (compRefl _))) ?_
    exact ⟨Common.subtype_refl _, fun _ h => h.elim False.elim False.elim⟩
  · intro _
    exact CommonEffectTypeNormalisation.subtype_top _
  · intro _ occurrence membership
    rcases membership with residual | gone | gone
    · exact residual.1
    · exact gone.elim
    · exact gone.elim

/-- Kernel implication, paired with the executable empty-return guard above.
It marks insufficiency of this resumption algorithm, not of declarative typing. -/
theorem mixed_pair_obstructs (empty : (resume mixedPair).alternatives.isEmpty = true) :
    ¬ ResolvedRecursiveCoreCompletenessI143C678 := by
  intro complete
  have admissible : mixedPair.Admissible := by
    unfold Input.Admissible mixedPair
    decide +kernel
  obtain ⟨a, member, _⟩ := complete 1 mixedPair admissible mixedResult mixed_pair_declared
  cases h : (resume mixedPair).alternatives with
  | nil => simp [h] at member
  | cons _ _ => simp [h] at empty


/-- No concrete row is required for the same-action rewrite at a pure Bool
condition. This lemma is about observations of the original judgment. -/
theorem repeated_action_handler_same {sigs : List SemanticSignature} {Γ : List (Binding scopes)}
    (b : Computation) (act : Γ[0]? = some (.mono b))
    (cond : Γ[1]? = some (.mono (Comp.pure Common.model (.base .bool))))
    (p : CommonEffectRequestGeneration.Permission) (op : Nat) (ret arm : Expr scopes)
    (out : Computation) :
    Typing sigs Γ (.handler p op (.var 0) ret arm) out ↔
      Typing sigs Γ (.handler p op (.branch (.var 1) (.var 0) (.var 0)) ret arm) out := by
  rw [Typing.handler_iff, Typing.handler_iff]
  simp only [same_branch b act cond]

/-- At the outer boundary a real function readback can be weakened without
requiring the engine to return another copy with the enlarged immediate row. -/
theorem one_actual_readback_weaken
    (a : Yulang.I141.C675.Alternative 1) (mem : a ∈ (resume one).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    let actual := a.instantiate rows values
    Declarative one (actual.1, Common.rowJoin actual.2 ((CommonSignedRows.commonAlgebra 1).head 19)) := by
  have admissible : one.Admissible := by
    unfold Input.Admissible one
    decide +kernel
  let actual := a.instantiate rows values
  have typed := resume_sound one admissible a mem rows values
  change Typing (declaredSignatures one) (declaredContext one) (.lam (.lit .int)) actual at typed
  change Typing (declaredSignatures one) (declaredContext one) (.lam (.lit .int))
    (actual.1, Common.rowJoin actual.2 ((CommonSignedRows.commonAlgebra 1).head 19))
  obtain ⟨arg, out, body, below⟩ := (Typing.lam_iff _ _ _ _).mp typed
  exact .lam body ⟨below.1, fun head accepted => .inl (below.2 head accepted)⟩


private def unitC : Computation := Comp.pure Common.model (.base .unit)
private def boolC (row : Common.Row) : Computation := (.base .bool,row)
private def callback (row : Common.Row) : Computation :=
  Comp.pure Common.model (Comp.arrow Common.model unitC (boolC row))
private def resultPair (captured localRow : Common.Row) : Computation :=
  (Common.model.pair (.base .bool) (.base .bool), Common.rowJoin captured localRow)
private def runType (captured localRow : Common.Row) : Computation :=
  Comp.pure Common.model (Comp.arrow Common.model (callback localRow) (resultPair captured localRow))
private def thunkType (captured localRow : Common.Row) : Computation :=
  Comp.pure Common.model (Comp.arrow Common.model unitC (resultPair captured localRow))
private def runExpr : Resolved 1 :=
  .lam (.pair (.app (.var 1) (.lit .unit)) (.app (.var 0) (.lit .unit)))
private def armThunk (operation : Nat) : Resolved 1 :=
  .lam (.app (.var 1) (.lam (.request operation (.lit .unit))))
private def bothExpr : Input 1 := ⟨[flip,other], [],
  .lam (.letE runExpr (.pair (armThunk 0) (armThunk 1)))⟩



#guard (infer bothExpr).alternatives.length == 2
#guard (resume bothExpr).alternatives.length == 2

private abbrev BothSigs := declaredSignatures bothExpr
private def opRow (key : Nat) : Common.Row := (CommonSignedRows.commonAlgebra 1).head key

private theorem pureCall (sigs : List SemanticSignature) (Γ : List (Binding 1))
    (f x : Expr 1) (arg out : Computation)
    (hf : Typing sigs Γ f (Comp.pure Common.model (Comp.arrow Common.model arg out)))
    (hx : Typing sigs Γ x arg) : Typing sigs Γ (.app f x) out := by
  exact .app hf hx ⟨Common.subtype_refl _, fun _ h => h.elim False.elim id⟩

private theorem runUnder (sigs : List SemanticSignature) (captured localRow : Common.Row) :
    Typing sigs [.mono (callback captured)] runExpr.embed (runType captured localRow) := by
  apply Typing.lam (a := callback localRow) (b := resultPair captured localRow) _ (compRefl _)
  apply Typing.pair (a := boolC captured) (b := boolC localRow)
  · exact pureCall _ _ _ _ unitC (boolC captured) (.var rfl (.mono (compRefl _))) (.lit (compRefl _))
  · exact pureCall _ _ _ _ unitC (boolC localRow) (.var rfl (.mono (compRefl _))) (.lit (compRefl _))
  · exact compRefl _

private theorem opCallback (Γ : List (Binding 1)) (position : Nat)
    (d : Declaration Empty) (key : Nat)
    (declared : BothSigs[position]? = some (CommonEffectDeclarationInterpretation.interpret Empty.elim d))
    (shape : d = ⟨0,key,[],.base .unit,.base .bool⟩) :
    Typing BothSigs Γ (.lam (.request position (.lit .unit))) (callback (opRow key)) := by
  subst d
  apply Typing.lam (a := unitC) (b := boolC (opRow key)) _ (compRefl _)
  refine .request
    (signature := CommonEffectDeclarationInterpretation.interpret Empty.elim
      (⟨0,key,[],.base .unit,.base .bool⟩ : Declaration Empty))
    (locals := Fin.elim0) (payloadRow := Common.rowEmpty) declared (.lit (compRefl _))
    (Common.subtype_refl _) ?_
  intro occurrence present
  rcases present with empty | present | empty
  · exact empty.elim
  · exact present
  · exact empty.elim

private theorem armUnder (captured : Common.Row) (position key : Nat)
    (declared : BothSigs[position]? =
      some (CommonEffectDeclarationInterpretation.interpret Empty.elim
        (⟨0,key,[],.base .unit,.base .bool⟩ : Declaration Empty))) :
    Typing BothSigs
      [.poly runExpr.embed [.mono (callback captured)],.mono (callback captured)]
      (armThunk position).embed (thunkType captured (opRow key)) := by
  apply Typing.lam (a := unitC) (b := resultPair captured (opRow key)) _ (compRefl _)
  apply pureCall _ _ _ _ (callback (opRow key)) (resultPair captured (opRow key))
  · exact .var rfl (.poly (runUnder _ captured (opRow key)) (Common.rowLe_refl _))
  · exact opCallback _ position _ key declared rfl

/-- One lexical captured f-row is shared. The first g use has flip, while
the second has other. This is the source derivation, not a claim that a
particular executable alternative already yields every such instantiation. -/
theorem both_shared_capture_independent_local (captured : Common.Row) :
    Declarative bothExpr (Comp.pure Common.model (Comp.arrow Common.model (callback captured)
      (Comp.pure Common.model
        (Common.model.pair (thunkType captured (opRow 19)).1 (thunkType captured (opRow 23)).1)))) := by
  change Typing BothSigs [] bothExpr.body.embed _
  apply Typing.lam _ (compRefl _)
  apply Typing.letValue (a := (runType captured Common.rowEmpty).1) rfl
    (runUnder _ captured Common.rowEmpty)
  refine .pair (armUnder captured 0 19 rfl) (armUnder captured 1 23 rfl) ?_
  exact ⟨Common.subtype_refl _, fun _ h => h.elim False.elim False.elim⟩

end Yulang.I143.C678.Audit

#print axioms Yulang.I143.C678.actualDeferred_exact
#print axioms Yulang.I143.C678.resumedDeferred_exact
#print axioms Yulang.I143.C678.resume_sound
#print axioms Yulang.I143.C678.reflexiveAtom_exact
#print axioms Yulang.I143.C678.reflexiveCore_exact
#print axioms Yulang.I143.C678.reflexivePass_exact
#print axioms Yulang.I143.C678.reduceDeferred_exact
#print axioms Yulang.I143.C678.ResolvedRecursiveCoreCompletenessI143C678
#print axioms Yulang.I143.C678.Audit.echo_declared
#print axioms Yulang.I143.C678.Audit.strip_models_eq
#print axioms Yulang.I143.C678.Audit.one_immediate_weakening

#print axioms Yulang.I143.C678.Audit.mixed_pair_declared
#print axioms Yulang.I143.C678.Audit.mixed_pair_obstructs

#print axioms Yulang.I143.C678.PairVariance.independent_pair_extrema
#print axioms Yulang.I143.C678.PairVariance.payload_continuation_upper_iff

#print axioms Yulang.I143.C678.PairVariance.pair_least_witness
#print axioms Yulang.I143.C678.PairVariance.payload_continuation_scoped_upper_iff

#print axioms Yulang.I143.C678.Audit.repeated_action_handler_same
#print axioms Yulang.I143.C678.Audit.one_actual_readback_weaken

#print axioms Yulang.I143.C678.ClauseRecovery.flatLower_necessary
#print axioms Yulang.I143.C678.ClauseRecovery.flatProblem_necessary
#print axioms Yulang.I143.C678.ClauseRecovery.solveClause_recovers_normal

#print axioms Yulang.I143.C678.Audit.both_shared_capture_independent_local
