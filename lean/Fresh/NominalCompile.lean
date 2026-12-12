import Fresh.NominalMachine

/-! Simulation of the fused code, including the computations resumed
    after every external operation. No typing premise is needed to
    preserve dispatch order or evaluation of the argument. -/
namespace Fresh.Effect.Branch.Nominal
open Machine
variable {n : Nat}

theorem initial (x : Term n) : Seg.Models (Seg.start (emit x)) (x.run {}) := simulation x

def Simple : Mode n → Prop
  | .make _ _ => False
  | _ => True

theorem evaluate {q : Seg.Config n} {t m} {next : Option Value → Run n}
    (ok : Seg.Models q t) (simple : Simple m)
    (post : ∀ v, Runs (finish m v) (next v)) : Runs (.work m q) (t.bind next) := by
  induction t generalizing q with
  | ret v =>
    obtain ⟨_,_,hit,h⟩ := ok.finite
    cases h
    apply Runs.work hit
    cases m <;> first | exact post v | contradiction
  | ask o x k ih =>
    obtain ⟨_,_,hit,h⟩ := ok.finite
    cases h with
    | @request _ _ r _ step =>
      apply Runs.work hit
      have ask : Runs (.ask o x m r) (.ask o x (fun i => (k i).bind next)) :=
        .ask (fun i => ih i (step i))
      cases m <;> first | exact ask | contradiction

theorem tail {q : Seg.Config n} {t} (ok : Seg.Models q t) : Runs (.work .finish q) t := by
  rw [← Trace.bind_ret t]
  exact evaluate ok trivial fun _ => .done

theorem produce {p : Escape.Image n} {q t d} {next : Option (Escape.FunctionValue n) → Run n}
    (ok : Escape.Tracks p q t) (bad : next none = .ret none)
    (post : ∀ c g, Escape.Closure.Implements c g → Runs (created p d (.ready c)) (next (some g))) :
    Runs (.work (.make p d) q) (t.bind next) := by
  have take : ∀ q e t, Escape.Shows p q e → Runs (created p d e) t →
      Runs (.work (.make p d) q) t := by
    intro q e t h go
    obtain ⟨_,hit⟩ := h.1
    obtain ⟨_,eq,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact .work eq go
  induction ok with
  | stuck h => rw [Trace.bind,bad]; exact take _ _ _ h .done
  | ready h impl => exact take _ _ _ h (post _ _ impl)
  | request h _ ih => exact take _ _ _ h (.ask ih)

theorem null (rs : Rows n) (k) :
    Runs (start (.null (target rs k))) (dispatch rs (some (k,.null))) := by
  simp only [target,dispatch]
  cases select rs k with
  | none => exact .done
  | some r =>
    obtain ⟨_,b⟩ := r
    cases b with
    | ignore x => exact tail (initial x)
    | _ => exact .done

theorem data (rs : Rows n) (k v) :
    Runs (finish (.data (target rs k)) v) ((wrap k .data v).bind (dispatch rs)) := by
  cases v with
  | none => cases target rs k <;> exact .done
  | some v =>
    simp only [target,wrap,Option.map_some,Trace.bind,dispatch]
    cases select rs k with
    | none => exact .done
    | some r =>
      obtain ⟨_,b⟩ := r
      cases b with
      | ignore x => exact tail (initial x)
      | read x => exact tail (Escape.converted x (γ := {}) (empty n) v)
      | call => exact .done

theorem fn (rs : Rows n) (k) (p : Escape.Image n) (c g) (h : Escape.Closure.Implements c g) :
    Runs (created p (target rs k) (.ready c)) (dispatch rs (some (k,.fn g))) := by
  simp only [target,dispatch]
  cases select rs k with
  | none => exact .done
  | some r =>
    obtain ⟨_,b⟩ := r
    cases b with
    | ignore x => exact tail (initial x)
    | read => exact .done
    | call x =>
      apply evaluate (m := .arg c) (initial x) trivial
      rintro (_|v)
      · exact .done
      · exact tail (h v)

theorem execute (rs : Rows n) (x : Subject n) :
    Runs (start (lower rs x)) (x.run.bind (dispatch rs)) := by
  induction x with
  | null k => exact null rs k
  | data k x =>
    rw [Subject.run,Trace.assoc]
    exact evaluate (initial x) (m := .data (target rs k)) trivial (data rs k)
  | fn k f =>
    rw [Subject.run,Trace.assoc]
    apply produce (p := f.emit) (d := target rs k) (Escape.replay f (initial f.action)) rfl
    exact fn rs k _
  | branch x a b il ir =>
    rw [Subject.run,Trace.assoc]
    apply evaluate (m := .test (lower rs a) (lower rs b)) (initial x) trivial
    rintro (_|v)
    · exact .done
    cases v with
    | bit t => cases t; exact ir; exact il
    | _ => exact .done

theorem correct {x : Source n} {p s} (ok : x.compile = some (s,p)) :
    s.OK x.run ∧ Runs (start p) x.run := by
  refine ⟨safety ((complete ..).mp ⟨_,ok⟩),?_⟩
  obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp ok
  cases e
  exact execute x.rows x.subject

end Fresh.Effect.Branch.Nominal
