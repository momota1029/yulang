import Fresh.EffectCasePrincipal

/-! Compatibility with the single-operation Trace interpreter and
    its existing residual rule. The body gets a pure binding for
    the payload and the unmodified continuation. -/
namespace Fresh.Effect.Branch
variable {n : Nat}

def selector (lit : Option Bool) : Pattern :=
  match lit with
  | none => .total
  | some b => .partialArm (fun x => decide (b = (x != 0)))

def single (z : Zone n) (mask : Permission) (key : Key) (lit : Option Bool)
    (body : Code n) (values : Option (Cases n)) : Handler n :=
  ⟨z,mask,[⟨key,lit,body,none⟩],values⟩

theorem single_residual (z : Zone n) (key lit) (body : Code n) (row : Events n) :
    Ops.residual [⟨key,lit,body,none⟩] z row = remaining row (origin z key) (selector lit) := by
  unfold Ops.residual remaining
  apply congrArg (fun f => row.filter f)
  funext o
  cases lit <;> by_cases m : o = origin z key <;>
    simp [Ops.removes,Operation.total,selector,Pattern.covers,m]

theorem single_run (z : Zone n) (mask key lit) (body : Code n) (values σ) (t : Run n) :
    (single z mask key lit body values).run σ t =
      t.handle (origin z key) (selector lit).matchesPayload (Returns.run values σ)
        (fun x k => body.run ((σ.push k).put (payload x))) := by
  induction t with
  | ret => rfl
  | ask o x k ih =>
    rw [Handler.run,Trace.handle]
    simp only [ih]
    simp only [single,Ops.run]
    by_cases hit : o = origin z key
    · cases lit with
      | none =>
        simp only [hit,ite_true,selector,Pattern.matchesPayload,and_self,Operation.arm,
          Arm.run,Pat.pick,Arm.test,Option.getD_none,Code.lit,Trace.bind]
      | some b =>
        by_cases test : b = (x != 0)
        · subst b
          simp [hit,selector,Pattern.matchesPayload,Operation.arm,Arm.run,Pat.pick,payload,
            Arm.test,Code.lit,Trace.bind]
        · simp [hit,selector,Pattern.matchesPayload,Operation.arm,Arm.run,Pat.pick,payload,test]
    · simp only [hit,ite_false,false_and]

theorem case_returns (x : Term n) (arms : ValueArms n) (Γ σ) :
    (x.casesOf arms).infer Γ =
      (x.infer Γ).bind (fun s => (Returns.infer Γ s.vals (some arms.compile)).map s.keep) ∧
    (x.casesOf arms).run σ = (x.run σ).bind (Returns.run (some arms.compile) σ) := by
  constructor <;> rfl

end Fresh.Effect.Branch
