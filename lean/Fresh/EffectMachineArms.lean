import Fresh.EffectMachineEnv

/-! Both tables share one guard instruction. Failure returns to the
    original store and subject. Operation matching checks the full mark
    before testing the payload or starting a guard. -/
namespace Fresh.Effect.Branch.Machine
variable {n : Nat}

def Test : Option (Instr n) → Option (Code n) → Prop
  | none, none => True
  | some p, some e => Compiles p e
  | _, _ => False

theorem match_arm {s : Locals n} {σ p b g body guard} {subj : Input n} {tail next}
    (same : Aligned s σ) (yes : Compiles b body) (test : Test g guard)
    (retry : Executes (.scan tail subj s,[]) next) :
    Executes (.scan (.cons subj.key p b g tail) subj s,[])
      (Arm.run ⟨p,body,guard⟩ σ subj.data next) := by
  apply Executes.scan
  simp only [scan,ite_true,Arm.run,Arm.test]
  cases m : p.pick subj.data with
  | none => exact retry
  | some v =>
    cases g <;> cases guard <;> simp only [Test] at test
    · exact yes (same.put v)
    · rename_i a _code
      refine (test (same.put v)).bind (.check b v tail subj s) _ (by intros; rfl) ?_
      rintro (_|u)
      · exact .done
      · cases u with
        | bit flag =>
          cases flag
          · exact retry
          · exact yes (same.put v)
        | _ => exact .done

def Values (tbl : Table n) (as : Cases n) :=
  (tbl = .nil ↔ as = []) ∧ ∀ {s σ}, Aligned s σ → ∀ x,
    Executes (.scan tbl (.value x) s,[]) (Cases.run σ x as)

theorem Values.empty : Values (n := n) .nil [] :=
  ⟨by simp,fun _ _ => .scan .done⟩

theorem Values.cons {tbl as p b g body guard} (rest : Values (n := n) tbl as)
    (yes : Compiles b body) (test : Test g guard) :
    Values (.cons none p b g tbl) (⟨p,body,guard⟩ :: as) := by
  refine ⟨by simp,?_⟩
  intro s σ same x
  rw [Cases.run]
  exact match_arm same yes test (rest.2 same x)

def Operations (z : Zone n) (tbl : Table n) (as : Ops n) :=
  ∀ {s σ}, Aligned s σ → ∀ o x rev next,
    Executes (.ask o x rev,[]) next →
    Executes (.scan tbl (.request o x rev) s,[]) (Ops.run z σ o x next as)

theorem Operations.empty (z : Zone n) : Operations z .nil [] := by
  intro s σ same o x rev next r
  rw [Ops.run]
  exact .scan r

def pattern : Option Bool → Pat
  | none => .bind
  | some b => .bit b

theorem Operations.cons {z : Zone n} {tbl as key lit b g body guard}
    (rest : Operations z tbl as) (yes : Compiles b body) (test : Test g guard) :
    Operations z (.cons (some (origin z key)) (pattern lit) b g tbl)
      (⟨key,lit,body,guard⟩ :: as) := by
  intro s σ same o x rev next fwd
  have retry := rest same o x rev next fwd
  rw [Ops.run]
  by_cases eq : o = origin z key
  · subst o
    rw [ite_eq_left rfl]
    cases lit <;> exact match_arm same yes test retry
  · apply Executes.scan
    simp only [scan,Subject.key,Option.some.injEq,eq,ite_false]
    exact retry

theorem Compiles.cases {a : Instr n} {tbl c as} (h : Compiles a c) (arms : Values tbl as) :
    Compiles (.cases a tbl) (.casesOf c as) := by
  intro s σ eq
  apply Executes.eval
  refine (h eq).bind (.cases tbl s) _ (by intros; rfl) ?_
  rintro (_|v)
  · exact .done
  · exact arms.2 eq v

theorem Compiles.install {a : Instr n} {c z allow op vals bs cs}
    (h : Compiles a c) (ops : Operations z op bs) (values : Values vals cs) :
    Compiles (.install a op vals) (.catchWith c (handler z allow bs cs)) := by
  intro s σ eq
  let f := Frame.handler op vals s
  apply Executes.eval
  apply (h eq).wrap f ((handler z allow bs cs).run σ)
  · intro v
    rw [Handler.run]
    cases v with
    | none => exact .done
    | some v =>
      cases vals with
      | nil =>
        have e := values.1.mp rfl
        subst cs
        exact .done
      | cons =>
        cases cs with
        | nil => cases values.1.mpr rfl
        | cons => exact values.2 eq v
  · intro o x rev k inner outer
    rw [Handler.run]
    exact ops (eq.push inner) o x (f :: rev) _ (.request outer)

end Fresh.Effect.Branch.Machine
