import Fresh.EscapeDrive

/-! Total refinement of an application, including all requests in
    function position, in the argument, and in every invoked body. -/
namespace Fresh.Effect.Branch.Escape
open Machine
variable {n : Nat}

inductive Runs : State n → Run n → Prop where
  | done {q d v} : step d q = some (.exit (.done v)) → Runs q (.ret v)
  | ask {q d o x c r k} : step d q = some (.exit (.ask o x c r)) →
      (∀ i, Runs (c,Seg.resume {} r i) (k i)) → Runs q (.ask o x k)
  | jump {q q' d t} : step d q = some (.jump q') → Runs q' t → Runs q t

inductive Agrees : Answer n → Run n → Prop where
  | done {v} : Agrees (.done v) (.ret v)
  | ask {o x c r k} : (∀ i, Runs (c,Seg.resume {} r i) (k i)) →
      Agrees (.ask o x c r) (.ask o x k)

theorem Runs.finite {q : State n} {t} (h : Runs q t) :
    ∃ b e, (∀ d, b ≤ d → observe d q = some e) ∧ Agrees e t := by
  induction h with
  | @done q b v hit => exact ⟨b,_,fun _ le => advance (stable hit le),.done⟩
  | @ask q b o x c r k hit next => exact ⟨b,_,fun _ le => advance (stable hit le),.ask next⟩
  | @jump q q' b t hit _ ih =>
    obtain ⟨i,e,obs,ok⟩ := ih
    refine ⟨b+i,e,fun d le => ?_,ok⟩
    rw [advance (stable hit (by omega : b ≤ d))]
    exact obs d (by omega)

theorem drive_more {q : State n} {l b d e} (hit : drive b l q = some e) (le : b ≤ d) :
    drive d l q = some e := by
  induction l generalizing q with
  | zero => contradiction
  | succ l ih =>
    obtain ⟨a,h,out⟩ := Option.bind_eq_some_iff.mp hit
    rw [drive,stable h le]
    cases a with
    | exit => exact out
    | jump => exact ih out

theorem Runs.observe_exact {q : State n} {t} (h : Runs q t) {d e}
    (hit : observe d q = some e) : Agrees e t := by
  obtain ⟨b,a,obs,agree⟩ := h.finite
  have eq := (obs (max b d) (Nat.le_max_left ..)).symm.trans (drive_more hit (Nat.le_max_right b d))
  exact Option.some.inj eq ▸ agree

inductive Continues : Step n → Run n → Prop where
  | done {v} : Continues (.exit (.done v)) (.ret v)
  | ask {o x c r k} : (∀ i, Runs (c,Seg.resume {} r i) (k i)) →
      Continues (.exit (.ask o x c r)) (.ask o x k)
  | jump {q t} : Runs q t → Continues (.jump q) t

theorem Continues.take {q : State n} {t d e} (h : Continues e t)
    (hit : step d q = some e) : Runs q t := by
  cases h with
  | done => exact .done hit
  | ask next => exact .ask hit next
  | jump next => exact .jump hit next

abbrev Return (n : Nat) := Option Value → Run n

def StackOK (stack : List (Closure n)) (ret : Return n) :=
  ∀ v, Continues (sendBack stack v) (ret v)

theorem work {q : Seg.Config n} {t stack ret} (ok : Seg.Models q t)
    (finish : StackOK stack ret) : Runs (⟨.work,stack⟩,q) (t.bind ret) := by
  induction t generalizing q with
  | ret v =>
    obtain ⟨d,c,hit,h⟩ := ok.finite
    cases h
    exact (finish v).take (d := d) (by simp only [step,hit]; rfl)
  | ask o x k ih =>
    obtain ⟨d,c,hit,h⟩ := ok.finite
    cases h with
    | @request _ _ r _ next =>
      apply Runs.ask (d := d) (c := ⟨.work,stack⟩) (r := r)
        (by simp only [step,hit]; rfl)
      exact fun i => ih i (next i)

theorem StackOK.push {stack : List (Closure n)} {ret c g}
    (ok : StackOK stack ret) (impl : Closure.Implements c g) :
    StackOK (c::stack) (fun a => (invoke g a).bind ret) := by
  rintro (_|x)
  · exact ok none
  · exact .jump (work (impl x) ok)

end Fresh.Effect.Branch.Escape
