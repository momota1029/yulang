import Fresh.EffectCaseSyntax

/-! The actual order of evaluation is independent of the coverage
    check. A guard may suspend before it selects the body or tail. -/
namespace Fresh.Effect.Branch
variable {n : Nat}

theorem Arm.missed (a : Arm n) (σ x next) (m : a.pat.pick x = none) :
    a.run σ x next = next := by rw [run,m]

theorem Arm.hit (a : Arm n) (σ x y next) (m : a.pat.pick x = some y)
    (yes : a.test.run (σ.put y) = .ret (some (.bit true))) :
    a.run σ x next = a.body.run (σ.put y) := by
  simp only [run,m,yes,Trace.bind]

theorem Arm.retry (a : Arm n) (σ x y next) (m : a.pat.pick x = some y)
    (no : a.test.run (σ.put y) = .ret (some (.bit false))) :
    a.run σ x next = next := by
  simp only [run,m,no,Trace.bind]

theorem Cases.first (σ : Store n) (x y) (left right : Pat) (b g : Code n) (tail)
    (hit : left.pick x = some y) :
    Cases.run σ x (⟨.either left right,b,some g⟩ :: tail) =
      (g.run (σ.put y)).bind fun r => match r with
        | some (.bit true) => b.run (σ.put y)
        | some (.bit false) => Cases.run σ x tail
        | _ => .ret none := by
  rw [Cases.run,Arm.run]
  simp only [Pat.pick,hit,Option.or,Arm.test,Option.getD_some]
  apply congrArg (Trace.bind (g.run (σ.put y)))
  funext r
  cases r with
  | none => rfl
  | some v => cases v <;> rfl

theorem Ops.forward {z : Zone n} {o : Mark n} {x : Nat} {ops : Ops n}
    (miss : ∀ a ∈ ops, o = origin z a.key → a.arm.pat.pick (payload x) = none)
    (σ next) : Ops.run z σ o x next ops = next := by
  induction ops with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨no,rest⟩ := List.forall_mem_cons.mp miss
    rw [Ops.run,ih rest]
    split
    · exact a.arm.missed _ _ _ (no (by assumption))
    · rfl

theorem Handler.miss (h : Handler n) (σ o x k)
    (skip : ∀ a ∈ h.ops, o = origin h.zone a.key → a.arm.pat.pick (payload x) = none) :
    h.run σ (.ask o x k) = .ask o x (fun y => h.run σ (k y)) := by
  rw [Handler.run,Ops.forward skip]

theorem Handler.hidden (h : Handler n) {o} (hidden : o ≠ origin h.zone o.key) (σ x k) :
    h.run σ (.ask o x k) = .ask o x (fun y => h.run σ (k y)) := by
  apply h.miss
  intro a _ same
  exact False.elim (hidden (by rw [same]; rfl))

theorem Handler.shallow (z : Zone n) (allow key b tail vals σ x k) :
    let h : Handler n := ⟨z,allow,⟨key,none,b,none⟩ :: tail,vals⟩
    h.run σ (.ask (origin z key) x k) = b.run ((σ.push k).put (payload x)) := by
  simp only [Handler.run,Ops.run,ite_true,Operation.arm,Arm.run,Pat.pick,Arm.test,
    Option.getD_none,Code.lit,Trace.bind]

theorem Handler.multishot (z : Zone n) (allow key tail vals σ x k i j) :
    let body : Code n := .bind (.resume 0 i) (.resume 0 j)
    let h : Handler n := ⟨z,allow,⟨key,none,body,none⟩ :: tail,vals⟩
    h.run σ (.ask (origin z key) x k) =
      (k i).bind fun a => match a with | some _ => k j | none => .ret none := by
  dsimp only
  rw [Handler.shallow]
  apply congrArg (Trace.bind (k i))
  funext r
  cases r <;> rfl

end Fresh.Effect.Branch
