import Goal.ApplyPrincipal
import Goal.Main
import Goal.LexicalWitness

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

namespace Yulang.Goal.ChecksC705

deriving instance DecidableEq for Bound, InferError
scoped instance schemeEq : DecidableEq Scheme := by
  intro a b
  cases a with
  | mk n rows ty =>
    cases b with
    | mk m qs out =>
      by_cases eq : n = m
      · subst m
        by_cases dataEq : rows = qs ∧ ty = out
        · exact isTrue (by rw [dataEq.1,dataEq.2])
        · exact isFalse (fun h => dataEq ⟨eq_of_heq ((Scheme.mk.injEq ..).mp h).2.1,
            eq_of_heq ((Scheme.mk.injEq ..).mp h).2.2⟩)
      · exact isFalse (fun h => eq (congrArg Scheme.parameters h))

scoped instance resultEq : DecidableEq (Except InferError Scheme) := by
  intro a b
  cases a with
  | error x =>
    cases b with
    | error y => exact decidable_of_iff (x = y) (Iff.of_eq (Except.error.injEq x y).symm)
    | ok _ => exact isFalse (by intro h; cases h)
  | ok x =>
    cases b with
    | error _ => exact isFalse (by intro h; cases h)
    | ok y => exact decidable_of_iff (x = y) (Iff.of_eq (Except.ok.injEq x y).symm)

theorem result_exists {r : Except InferError Scheme} (yes : r.isOk = true) :
    ∃ s, r = .ok s := by
  cases r with
  | error why => simp [Except.isOk,Except.toBool] at yes
  | ok s => exact ⟨s,rfl⟩

private def empty : Env := ⟨[],[]⟩
private def identity : Expr := .lam (.var 0)
private def constExpr : Expr := .lam (.lam (.var 1))
private def litInt : Expr := .lit (.int 7)
private def litBool : Expr := .lit (.bool true)

private def succeeds (env : Env) (e : Expr) : Bool :=
  match Impl.infer env e with
  | .ok _ => true
  | .error _ => false

private def rankOne : Signature := ⟨1,.arrow (.param 0) (.param 0)⟩
private def ambient : Env := ⟨[rankOne],[]⟩

#guard succeeds empty identity
#guard succeeds empty constExpr
#guard succeeds ambient (.var 0)
#guard succeeds ambient (.lam (.var 1))
#guard succeeds empty (.app identity litInt)
#guard succeeds empty (.app (.app constExpr litInt) litBool)
#guard succeeds ambient (.app (.var 0) litBool)
#guard !succeeds empty (.var 0)
#guard !succeeds empty (.app litInt litBool)

private abbrev idScheme : Scheme :=
  ⟨1,[],.arrow (.param 0) (.param 0)⟩

private abbrev appliedId : Scheme :=
  Apply.packet idScheme (Impl.literalScheme (.int 7)) (.param 0) (.param 0)

/-- The successful application retains its inferred bound: the checked return
is not specialized to the default nonemptiness witness. -/
theorem identity_application_returns_int :
    Impl.infer empty (.app identity litInt) = .ok appliedId ∧
      appliedId.Instance .int := by
  constructor
  · exact Impl.keepBase _ _ _ (by rfl)
  · refine ⟨fun _ _ => .int, ?_, ?_, rfl⟩
    · intro i casts depth probe known
      cases depth <;> cases probe <;> exact known
    · intro bound mem
      change bound ∈ [Bound.accepts Ty.int (Ty.param 0)] at mem
      have same : bound = Bound.accepts Ty.int (Ty.param 0) := List.mem_singleton.mp mem
      subst bound
      exact Apply.checkDemand_sound _ _ rfl

/-- Regression at the real entry, not only at the graph or witness evaluator. -/
theorem self_application_at_entry :
    Impl.infer empty LexicalWitness.selfApplication = .ok LexicalWitness.selfScheme ∧
      LexicalWitness.selfScheme.Instance (.arrow (.inter .int (.arrow .int .bool)) .bool) :=
  ⟨by decide +kernel,LexicalWitness.self_application_has_finite_instance⟩

private def expectsFunction : Signature := ⟨0,.arrow (.arrow .int .int) .bool⟩
private def fixedFunction : Signature := ⟨0,.arrow .int .int⟩
private def higherEnvironment : Env := ⟨[expectsFunction,fixedFunction], []⟩
private def higherSource : Expr := .app (.var 0) (.lam (.var 0))

#guard succeeds higherEnvironment (.app (.var 0) (.var 1))
#guard succeeds higherEnvironment higherSource
#guard !succeeds higherEnvironment (.app (.var 0) litBool)
#guard !succeeds empty (.app LexicalWitness.selfApplication litInt)

#guard GroundCheck.accepts (Ty.arrow .int .int) (Ty.arrow .int .int)
#guard GroundCheck.accepts
  (Ty.record (.cons 5 .int (.cons 5 .bool .nil)))
  (Ty.record (.cons 5 .int .nil))
#guard !GroundCheck.accepts
  (Ty.record (.cons 5 .int (.cons 5 .bool .nil)))
  (Ty.record (.cons 5 .bool .nil))
#guard !GroundCheck.accepts (Ty.union .int .bool) .bool

private def higherScheme : Scheme :=
  ⟨4, [.subtype (.arrow (.arrow .int .int) .bool) (.arrow (.param 0) (.param 1)),
       .accepts (.arrow (.param 3) (.param 3)) (.param 0)], .param 1⟩

/-- Passing the inferred identity to a function with a fixed higher-order
demand succeeds at the real entry and retains a Boolean result instance. -/
theorem higher_application_returns_bool :
    Impl.infer higherEnvironment higherSource = .ok higherScheme ∧
      higherScheme.Instance .bool := by
  constructor
  · decide +kernel
  · have concrete : higherScheme.body.subst (LexicalWitness.guidedProposal higherScheme) = .bool := rfl
    simpa only [concrete] using LexicalWitness.guided_instance higherScheme rfl

private def separatesInstances : Signature :=
  ⟨0,.arrow (.arrow .int .int) (.arrow (.arrow .bool .bool) .unit)⟩
private def twoUseEnvironment : Env := ⟨[separatesInstances,rankOne],[]⟩
#guard succeeds twoUseEnvironment (.app (.app (.var 0) (.var 1)) (.var 1))
#guard succeeds empty (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))
#guard succeeds empty (.app LexicalWitness.selfApplication identity)

private def ordinaryEnum : Env := ⟨[],[⟨[[],[.int,.bool]]⟩]⟩
#guard succeeds ordinaryEnum (.ctor 0 0)
#guard succeeds ordinaryEnum (.ctor 0 1)
#guard succeeds ordinaryEnum (.app (.app (.ctor 0 1) litInt) litBool)
#guard !succeeds ordinaryEnum (.app (.ctor 0 1) litBool)
#guard !succeeds ordinaryEnum (.ctor 0 2)
#guard !succeeds ordinaryEnum (.ctor 1 0)

theorem enum_payload_constructor :
    Impl.infer ordinaryEnum (.ctor 0 1) = .ok (MonomorphicCtor.schemeOf 0 [.int,.bool]) ∧
      (MonomorphicCtor.schemeOf 0 [.int,.bool]).Instance
        (.arrow .int (.arrow .bool (.nominal 0))) :=
  ⟨Impl.keepBase _ _ _ (by rfl),(MonomorphicCtor.instance_iff _ _ _).mpr rfl⟩

private def bottomEnv : Env := ⟨[⟨0,.never⟩],[]⟩

theorem bottom_callee_returns :
    ∃ scheme, Impl.infer bottomEnv (.app (.var 0) litInt) = .ok scheme := by
  -- The literal contributes no slot, so the source-computed budget is three.
  refine ⟨⟨3,[.subtype .never (.arrow (.param 0) (.param 1)),.accepts .int (.param 0)],
    .param 1⟩,?_⟩
  decide +kernel

private def returnedCallable : Expr := .app (.app identity identity) litInt
private def returnedCallableScheme : Scheme := ⟨6,
    [.subtype (.param 3) (.arrow (.param 0) (.param 1)),
     .subtype (.arrow (.param 4) (.param 4)) (.arrow (.param 2) (.param 3)),
     .accepts (.arrow (.param 5) (.param 5)) (.param 2),
     .accepts .int (.param 0)], .param 1⟩

/-- A computed call result can itself be used as a callee. The first pass
does not establish this, but result-to-callee propagation supplies a model. -/
theorem apply_an_inferred_result :
    Impl.infer empty returnedCallable = .ok returnedCallableScheme :=
  by decide +kernel

#guard succeeds empty returnedCallable

private def nestedIntModel (p : Polarity) (i : Fin 6) : Ty Empty p :=
  if i.val = 2 ∨ i.val = 3 ∨ i.val = 4 then .arrow .int .int else .int

/-- The actual inferred result of applying identity to identity and then to
an integer keeps an integer model, not merely the proposed default model. -/
theorem nested_application_has_int :
    returnedCallableScheme.Instance .int := by
  refine ⟨nestedIntModel,?_,?_,rfl⟩
  · intro i casts k q h
    by_cases choose : i.val = 2 ∨ i.val = 3 ∨ i.val = 4
    · simp [nestedIntModel,choose] at h ⊢
      exact PolarView.demandView_guarantees (.arrow .int .int) casts k q h
    · simp [nestedIntModel,choose] at h ⊢
      exact PolarView.demandView_guarantees .int casts k q h
  · intro b used
    change b ∈
      [Bound.subtype (Ty.param (3 : Fin 6)) (Ty.arrow (.param 0) (.param 1)),
       Bound.subtype (Ty.arrow (.param 4) (.param 4)) (Ty.arrow (.param 2) (.param 3)),
       Bound.accepts (Ty.arrow (.param 5) (.param 5)) (Ty.param 2),
       Bound.accepts Ty.int (Ty.param 0)] at used
    rcases List.mem_cons.mp used with first | afterFirst
    · subst b
      exact Order.subtype_refl (.arrow .int .int)
    rcases List.mem_cons.mp afterFirst with second | afterSecond
    · subst b
      exact Order.subtype_refl (.arrow (.arrow .int .int) (.arrow .int .int))
    rcases List.mem_cons.mp afterSecond with third | afterThird
    · subst b
      exact (GroundCheck.accepts_iff (.arrow .int .int) (.arrow .int .int)).mp rfl
    have fourth := List.mem_singleton.mp afterThird
    subst b
    exact (GroundCheck.accepts_iff .int .int).mp rfl

/-- Historical C705 check: the base route alone could not infer an empty
record. The extended public entry now constructs it. -/
theorem record_gap :
    Typing empty (.record []) (Ty.record .nil) ∧
      Impl.inferBase empty (.record []) = .error .untypable :=
  ⟨LocalTyping.record FieldsTyping.nil,rfl⟩

private def unitLet : Expr := .letE (.lit .unit) (.var 0)

theorem let_gap :
    Typing empty unitLet .unit ∧ Impl.inferBase empty unitLet = .error .untypable :=
  ⟨LocalTyping.letMono (LocalTyping.lit (value := .unit))
    (LocalTyping.var rfl BindingTyping.mono),rfl⟩

private def computedRhs : Expr := .app (.lam (.var 0)) (.lit .unit)
private def computedLet : Expr := .letE computedRhs (.var 0)

/-- The C706 annotation-only route cannot read this symbolic result.
C707 keeps the shared assignment through a compiler for the body. -/
theorem computed_let_gap :
    ComputedLet.read (Apply.packet idScheme (Impl.literalScheme .unit) (.param 0) (.param 0)).body = none :=
  rfl

/-- The old shared emitter alone misses this valid alias. The actual entry
now uses the verified scope rewrite before retrying that same emitter. -/
theorem computed_nested_scope_gap :
    Typing empty (.letE computedRhs (.lam (.letE (.var 1) (.var 0)))) (.arrow .any .unit) ∧
      SharedMono.run empty (Apply.packet idScheme (Impl.literalScheme .unit) (.param 0) (.param 0))
        (.lam (.letE (.var 1) (.var 0))) = none := by
  constructor
  · apply LocalTyping.letMono (type := .unit) ?_
      (LocalTyping.lam (LocalTyping.letMono (type := .unit)
        (LocalTyping.var rfl BindingTyping.mono) (LocalTyping.var rfl BindingTyping.mono)))
    apply LocalTyping.app (input := .unit)
    · exact LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter
        (PolarView.demandView_guarantees (.unit : MonoTy))))
    · exact LocalTyping.check (LocalTyping.lit (value := .unit)) ((GroundCheck.accepts_iff _ _).mp rfl)
  · rfl

private theorem apply_unit_identity {enums : List EnumDecl} {ctx : List Binding} {rhs : Expr}
    (haveUnit : LocalTyping enums ctx rhs (.unit : MonoTy)) :
    LocalTyping enums ctx (.app (.lam (.var 0)) rhs) (.unit : MonoTy) :=
  LocalTyping.app (input := .unit)
    (LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter
      (PolarView.demandView_guarantees (.unit : MonoTy)))))
    (LocalTyping.check haveUnit ((GroundCheck.accepts_iff _ _).mp rfl))

abbrev doubleComputed : Expr :=
  .letE computedRhs (.lam (.letE (.app (.lam (.var 0)) (.var 1)) (.var 0)))

/-- The computed RHS under a lambda was outside variable-alias erasure;
the mixed emitter can now check the original expression without erasing it. -/
theorem double_computed_gap :
    Typing empty doubleComputed (.arrow .any .unit) ∧
      SharedMono.run empty (Apply.packet idScheme (Impl.literalScheme .unit) (.param 0) (.param 0))
        (.lam (.letE (.app (.lam (.var 0)) (.var 1)) (.var 0))) = none := by
  refine ⟨?_,rfl⟩
  exact LocalTyping.letMono (apply_unit_identity (LocalTyping.lit (value := .unit)))
    (LocalTyping.lam (LocalTyping.letMono (apply_unit_identity (LocalTyping.var rfl BindingTyping.mono))
      (LocalTyping.var rfl BindingTyping.mono)))

abbrev innerValue : Expr := .lam (.letE (.lam (.var 0)) (.app (.var 0) (.lit .unit)))

/-- The checked value signature is no longer an alias in this example. -/
theorem lexical_value_gap :
    Typing empty innerValue (.arrow .any .unit) ∧
      LexicalWitness.run empty innerValue = none := by
  refine ⟨?_,rfl⟩
  apply LocalTyping.lam
  apply LocalTyping.letMono (type := .arrow .unit .unit)
  · exact LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter
      (PolarView.demandView_guarantees (.unit : MonoTy))))
  · exact LocalTyping.app (input := .unit) (LocalTyping.var rfl BindingTyping.mono)
      (LocalTyping.check (LocalTyping.lit (value := .unit)) ((GroundCheck.accepts_iff _ _).mp rfl))

abbrev innerCapturedValue : Expr :=
  .lam (.letE (.lam (.var 1)) (.app (.var 0) (.lit .unit)))

/-- The capture cannot be promoted to an independent closed signature.
The scoped template path instead preserves its relation to the outer input. -/
theorem lexical_captured_value_gap :
    Typing empty innerCapturedValue (.arrow .unit .unit) ∧
      ClosedValues.encode empty (.lam (.var 1)) = none := by
  refine ⟨?_,rfl⟩
  apply LocalTyping.lam
  apply LocalTyping.letMono (type := .arrow .unit .unit)
  · exact LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter
      (PolarView.demandView_guarantees (.unit : MonoTy))))
  · exact LocalTyping.app (input := .unit) (LocalTyping.var rfl BindingTyping.mono)
      (LocalTyping.check (LocalTyping.lit (value := .unit)) ((GroundCheck.accepts_iff _ _).mp rfl))

abbrev innerCapturingApplication : Expr :=
  .lam (.letE (.lam (.app (.lam (.var 0)) (.var 1))) (.app (.var 0) (.lit .unit)))

theorem general_captured_value_was_not_generated :
    Typing empty innerCapturingApplication (.arrow .unit .unit) ∧
      MixedMono.runLexical empty innerCapturingApplication = none := by
  refine ⟨?_,rfl⟩
  apply LocalTyping.lam
  apply LocalTyping.letMono (type := .arrow .unit .unit)
  · exact LocalTyping.lam (apply_unit_identity (LocalTyping.var rfl (BindingTyping.parameter
      (PolarView.demandView_guarantees (.unit : MonoTy)))))
  · exact LocalTyping.app (input := .unit) (LocalTyping.var rfl BindingTyping.mono)
      (LocalTyping.check (LocalTyping.lit (value := .unit)) ((GroundCheck.accepts_iff _ _).mp rfl))

end Yulang.Goal.ChecksC705
