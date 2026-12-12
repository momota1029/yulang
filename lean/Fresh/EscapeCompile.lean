import Fresh.EscapePaths

/-! The checker and the executing code take the same source program.
    All continuations retained while the argument is being evaluated
    are ordinary first-order data. -/
namespace Fresh.Effect.Branch.Escape
open Machine
variable {n : Nat}

theorem make_step {m : Image n} {q e} (h : Shows m q e) (stack p) :
    ∃ d, step d (⟨.make m p,stack⟩,q) = some (created m p stack e) := by
  obtain ⟨d,obs⟩ := h.1
  obtain ⟨c,hit,rfl⟩ := Option.map_eq_some_iff.mp obs
  exact ⟨d,by simp only [step,hit]; rfl⟩

def ExecutesWith (p : Program n) (t : Run n) :=
  ∀ stack ret, StackOK stack ret → Runs (enter stack p) (t.bind ret)

theorem make {m : Image n} {q t p arg} (h : Tracks m q t)
    (sub : ExecutesWith p arg) (stack ret) (ok : StackOK stack ret) :
    Runs (⟨.make m p,stack⟩,q) ((t.bind (applyTo arg)).bind ret) := by
  rw [Trace.assoc]
  induction h with
  | stuck showBad =>
    obtain ⟨_,hit⟩ := make_step showBad stack p
    exact (ok none).take hit
  | ready obs impl =>
    obtain ⟨_,hit⟩ := make_step obs stack p
    simp only [Trace.bind,applyTo,Trace.assoc]
    exact .jump hit (sub _ _ (ok.push impl))
  | request obs _ ih =>
    obtain ⟨_,hit⟩ := make_step obs stack p
    exact .ask hit ih

theorem execute {x : Expr n} {s p} (h : x.compile = some (s,p)) :
    ExecutesWith p x.run := by
  induction x generalizing s p with
  | eval x =>
    obtain ⟨_,ok,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    intro stack ret finish
    exact work (q := Seg.start (Machine.emit x)) (simulation x) finish
  | apply f arg ih =>
    simp only [Expr.compile,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨_,_⟩,l,⟨_,_⟩,r,e⟩ := h
    cases e
    exact make (compiled r).2 (ih l)

theorem correct {x : Expr n} {s p} (h : x.compile = some (s,p)) :
    s.OK x.run ∧ Runs (enter [] p) x.run := by
  have ok : StackOK (n := n) [] Trace.ret := by rintro (_|v) <;> exact .done
  exact ⟨safety ((exact ..).mp ⟨_,h⟩),by simpa only [Trace.bind_ret] using execute h [] _ ok⟩

theorem pure {x : Expr n} {s p} (h : x.compile = some (s,p)) (row : s.row = []) :
    ∃ b v, (∀ d, b ≤ d → observe d (enter [] p) = some (.done (some v))) ∧
      x.run = .ret (some v) ∧ point v ∈ s.vals := by
  obtain ⟨safe,runs⟩ := correct h
  obtain ⟨v,eq,mem⟩ := safe.closed row
  rw [eq] at runs
  obtain ⟨b,e,hit,ok⟩ := runs.finite
  cases ok
  exact ⟨b,v,hit,eq,mem⟩

end Fresh.Effect.Branch.Escape
