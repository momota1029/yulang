import Fresh.EffectOpenBuild

/-! Value and request arms share binding and guard checking.
    A guard contributes effects but never subtracts alternatives. -/
namespace Fresh.Effect.Branch.Open
variable {n : Nat}

structure ArmBuilder (b : Arm n) where
  build : Frame n → Ty → Plan n
  correct : ∀ Γ d a, (build Γ d).close a = b.infer (Γ.read a) (d.read a.vals)

def arm (b : Arm n) (body : Builder b.body) (test : Builder b.test) : ArmBuilder b where
  build Γ d :=
    let ctx := Γ.put (.bound b.pat d)
    let g := test.build ctx
    (g.require (.boolean g.out.vals)).pair (body.build ctx) Result.keep
  correct Γ d a := by
    let ctx := Γ.put (.bound b.pat d)
    have eq : b.context (Γ.read a) (d.read a.vals) = ctx.read a := rfl
    simp only [Plan.keep,Plan.close_require,Arm.infer,eq,← test.correct ctx a,
      ← body.correct ctx a]
    change ((if _ then (test.build ctx).close a else none).bind _) = _
    cases h : (test.build ctx).close a with
    | none => split <;> rfl
    | some s =>
      cases Plan.value h
      by_cases k : (Test.boolean (test.build ctx).out.vals).check a.vals = true <;>
        simp only [ctx,Test.check,Result.read,Option.bind_some] at * <;> simp [k]

structure Table (as : Cases n) where
  build : Frame n → Split → Plan n
  correct : ∀ Γ s a, (build Γ s).close a = Cases.infer (Γ.read a) (s.read a.vals) as

def Table.nil : Table (n := n) [] where
  build _ s := Plan.empty.require (.closed s.pending)
  correct Γ s a := by simp [Plan.close_require,Test.check,Cases.infer,Split.read]; rfl

def Table.cons {b : Arm n} {as : Cases n} (l : ArmBuilder b) (r : Table as) :
    Table (b :: as) where
  build Γ s :=
    (l.build Γ s.remaining).pair (r.build Γ (s.skip b.pat b.guard.isSome)) Result.merge
  correct Γ s a := by
    rw [Plan.merge,l.correct,r.correct,Split.skipped]
    rfl

def Builder.casesOf {x : Code n} {as} (b : Builder x) (rows : Table as) :
    Builder (x.casesOf as) where
  build Γ :=
    let p := b.build Γ
    p.pair (rows.build Γ (.start p.out.vals)) Result.keep
  correct Γ a := by
    simp only [Code.casesOf,← b.correct Γ a]
    exact Plan.step _ a (fun s => rows.build Γ (.start s.vals))
      (fun s => Cases.infer (Γ.read a) (.start s.vals) as) (rows.correct _ _ _)

structure Operations (as : Ops n) where
  build : Frame n → Permission → Plan n
  correct : ∀ Γ m a, (build Γ m).close a = Ops.infer (Γ.read a) m as

def Operations.nil : Operations (n := n) [] where
  build _ _ := .empty
  correct _ _ _ := rfl

def Operations.cons (b : Operation n) {as} (l : ArmBuilder b.arm) (r : Operations as) :
    Operations (b :: as) where
  build Γ m :=
    if m.allows b.key then
      (l.build Γ (.fixed booleans)).pair (r.build Γ m) Result.merge
    else .bad
  correct Γ m a := by
    rw [Ops.infer]
    split
    · rw [Plan.merge,l.correct,r.correct]; rfl
    · rfl

end Fresh.Effect.Branch.Open
