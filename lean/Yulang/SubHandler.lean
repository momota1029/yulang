import Yulang.UnifiedInference

/-!
§5.2–5.4. The two identity arms in Y2 examples/effect-hygiene/
02_local_sub_handler.yu. Keys and boundary annotations have been resolved.
The operation clause returns the payload without resuming. The shared
model gives all operations an atomic response, so this operational fact
does not require, or prove, subtyping rules for the source type never.
-/
namespace Yulang.UnifiedInference.SubHandler

open Directed OperationalTyping InfiniteOperationalCorrespondence
open OperationalCorrespondence (erase)
open InfiniteRowHygiene (residualRow emptyRow)
open Inference (Comp)
open RecursiveRows (SetRow)

variable {n : Nat} {Key Atom : Type} [DecidableEq Key] (ret : Key)

def run {Γ : List Shape} (action : Expr n Key Atom Γ .atom) : Expr n Key Atom Γ .atom :=
  .handler ret .atom action (.var .here) (.var .here)

variable (action : Expr n Key Atom [] .atom)

theorem normal (v : Atom) (done : eval Env.nil action = .pure v) :
    eval Env.nil (run ret action) = .pure v := by
  simp only [run, eval, done, Computation.shallowHandle, Env.cons_here]

variable {mark : Occurrence n Key} {payload : Atom} {resume : Atom → Tree n Key Atom .atom}

theorem stop (sent : eval Env.nil action = .request mark payload resume)
    (visible : Capturable [ret] mark) :
    eval Env.nil (run ret action) = .pure payload := by
  simp only [run, eval, sent, Computation.shallowHandle, ite_eq_left visible, Env.cons_here]

theorem forward (sent : eval Env.nil action = .request mark payload resume)
    (outside : ¬ Capturable [ret] mark) :
    eval Env.nil (run ret action) =
      .request mark payload (fun v =>
        Computation.shallowHandle [ret] Computation.pure
          (fun _ x _ => .pure x) (resume v)) := by
  simp only [run, eval, sent, Computation.shallowHandle, ite_eq_right outside, Env.cons_here]

theorem return_payload (v : Atom) :
    eval (n := n) Env.nil (run ret (.request ret (.lit v))) = .pure v := by
  apply stop (mark := raw ret) (resume := fun x => .pure x) _ _ rfl
  simp [Capturable, raw]

theorem unrelated (note : Key) (different : note ≠ ret) (msg v : Atom) :
    eval (n := n) Env.nil (run ret (.letE (.request note (.lit msg)) (.lit v))) =
      .request (raw note) msg (fun _ => .pure v) := by
  have pass : ¬ Capturable [ret] (raw (n := n) note) := by simp [Capturable, raw, different]
  simp only [run, eval, Computation.bind, Computation.shallowHandle, ite_eq_right pass, Env.cons_here]

/-- The least contribution of the two identity arms for a given input.
The union keeps the operation payload even if no request is observed. -/
def output (input : CoreComp n Key) : CoreComp n Key :=
  (.union input.1 (.base .unit), residualRow [ret] input.2)

private theorem closed (e : Expr n Key Atom [] .atom) (c : CoreComp n Key) :
    Instance (infer (α := Empty) [] (.last e)) Empty.elim c ↔ CoreTyping [] (erase e) c :=
  infer_exact [] (.last e) Empty.elim c [] (RecursiveEffects.EnvRel.nil _ _ _ _)

theorem run_exact (result : CoreComp n Key) :
    Instance (infer (α := Empty) [] (.last (run ret action))) Empty.elim result ↔
      ∃ input, Instance (infer (α := Empty) [] (.last action)) Empty.elim input ∧
        Comp.le (Model n Key) (output ret input) result := by
  rw [closed]
  simp only [run, erase, OperationalCorrespondence.varIndex]
  constructor
  · intro typed
    cases typed with
    | handler act returned operated bound row =>
      refine ⟨_, (closed _ _).mpr act, ?_, fun _ h => row _ (.inl h)⟩
      cases returned with
      | var hit typed =>
        simp at hit
        subst_vars
        cases typed with
        | mono left =>
          cases operated with
          | var hit typed =>
            simp at hit
            subst_vars
            cases typed with
            | mono right =>
              exact StructuralBase.Subtype.trans
                (StructuralBase.union_mono left.1 right.1) bound
  · rintro ⟨input, ok, lower⟩
    apply RecursiveEffects.Typing.handler (input := input)
      (returned := ((input.1, emptyRow) : CoreComp n Key))
      (operated := ((.base .unit, emptyRow) : CoreComp n Key))
    · exact (closed _ _).mp ok
    · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
    · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
    · exact lower.1
    · exact fun _ h => h.elim (lower.2 _) (fun bad => bad.elim False.elim False.elim)

/-- The least semantic solution can be transported through `sub`, even
when it contains an infinite row. No solver-completeness premise. -/
theorem least (input : CoreComp n Key)
    (ok : Instance (infer (α := Empty) [] (.last action)) Empty.elim input)
    (lower : ∀ c, Instance (infer (α := Empty) [] (.last action)) Empty.elim c →
      Comp.le (Model n Key) input c) :
    Instance (infer (α := Empty) [] (.last (run ret action))) Empty.elim (output ret input) ∧
    (∀ depth, SafePrefix (output ret input) depth (eval Env.nil (run ret action))) ∧
    ∀ c, Instance (infer (α := Empty) [] (.last (run ret action))) Empty.elim c →
      Comp.le (Model n Key) (output ret input) c := by
  have handled := (run_exact ret action (output ret input)).mpr
    ⟨input, ok, .refl _, fun _ h => h⟩
  refine ⟨handled, fun depth => sound (α := Empty) [] _ Empty.elim _ Env.nil depth handled
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩, ?_⟩
  intro c instanceOk
  obtain ⟨other, otherOk, bound⟩ := (run_exact ret action c).mp instanceOk
  have le := lower other otherOk
  exact ⟨.trans (StructuralBase.union_mono le.1 (.refl _)) bound.1,
    fun mark h => bound.2 mark ⟨le.2 mark h.1, h.2⟩⟩

theorem solve_input (answer : Projection.Input n Key)
    (solved : Projection.leastResult (infer (α := Empty) [] (.last action))
      Empty.elim = some answer) :
    let result := output ret (Projection.decode answer)
    Instance (infer (α := Empty) [] (.last (run ret action))) Empty.elim result ∧
    (∀ depth, SafePrefix result depth (eval Env.nil (run ret action))) ∧
    ∀ c, Instance (infer (α := Empty) [] (.last (run ret action))) Empty.elim c →
      Comp.le (Model n Key) result c := by
  have source := leastResult_closed solved
  exact least ret action _ ((closed _ _).mpr source.1)
    (fun c h => source.2.2 c ((closed _ _).mp h))

variable (scope : Fin n) (first inner outer : Atom)

/-- The callback in §5.4 is passed as a function. Transport applies
when the function runs, not when its closure is constructed. -/
def invoke : Expr n Key Atom [] .atom :=
  .app (.lam (.pure (.arrow .atom [] .atom [raw ret]))
    (run ret (.letE (.boundary (.protect scope allowNone) (.app (.var .here) (.lit first)))
      (.request ret (.lit inner)))))
    (.lam (.pure .atom) (.request ret (.var .here)))

def nested : Expr n Key Atom [] .atom :=
  run ret (.letE (.boundary (.release scope allowNone) (invoke ret scope first inner))
    (.request ret (.lit outer)))

/-- If an external handler did resume the protected request, the next
return would be local. Thus the forwarded continuation is not discarded. -/
theorem invoke_tree :
    eval Env.nil (invoke ret scope first inner) =
      .request (protect scope allowNone (raw ret)) first (fun _ => .pure inner) := by
  have blocked := protected_not_capturable [ret] scope allowNone (raw ret) rfl rfl
  have localRet : Capturable [ret] (raw (n := n) ret) := by simp [Capturable, raw]
  simp only [invoke, run, eval, Computation.bind, Env.cons_here, Computation.mapRequests,
    Boundary.transform, Computation.shallowHandle, ite_eq_right blocked, ite_eq_left localRet]

theorem nested_tree : eval Env.nil (nested ret scope first inner outer) = .pure first := by
  have outerRet : Capturable [ret] (raw (n := n) ret) := by simp [Capturable, raw]
  simp only [nested, run, eval, invoke_tree, Computation.mapRequests, Boundary.transform,
    release_protect, Computation.bind, Computation.shallowHandle, ite_eq_left outerRet,
    Env.cons_here]

/-- At the inner boundary the row must include exactly this protected
occurrence as a lower bound. The local occurrence is discharged. -/
theorem invoke_exact (r : SetRow n Key) :
    Instance (infer (α := Empty) [] (.last (invoke ret scope first inner)))
      Empty.elim (.base .unit, r) ↔ r (protect scope allowNone (raw ret)) := by
  constructor
  · intro ok
    have valid := sound (α := Empty) [] _ Empty.elim _ Env.nil 1 ok
      ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩
    simp only [code, invoke_tree, SafePrefix] at valid
    exact valid.1
  · intro protectedMem
    let unit : CoreComp n Key := (.base .unit, emptyRow)
    let sent : CoreComp n Key := (.base .unit, fun mark => mark = raw ret)
    let callback := Comp.pure (Model n Key) (Comp.arrow (Model n Key) unit sent)
    let hidden := protect scope allowNone (raw ret)
    let brought : CoreComp n Key := (.base .unit, fun mark => mark = hidden)
    let both : CoreComp n Key := (.base .unit, fun mark => mark = hidden ∨ mark = raw ret)
    apply (closed _ _).mpr
    simp only [invoke, run, erase, OperationalCorrespondence.varIndex]
    apply RecursiveEffects.Typing.app (a := callback) (b := brought) (ef := emptyRow)
    · apply RecursiveEffects.Typing.lam (a := callback) (b := brought)
      · apply RecursiveEffects.Typing.handler (input := both) (returned := unit) (operated := unit)
        · apply RecursiveEffects.Typing.letComputed (a := brought) (b := sent)
          · apply RecursiveEffects.Typing.boundary (input := sent)
            · apply RecursiveEffects.Typing.app (a := unit) (b := sent) (ef := emptyRow)
              · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
              · exact .lit ⟨.refl _, fun _ h => h⟩
              · exact ⟨.refl _, fun _ h => h.elim False.elim id⟩
            · exact .refl _
            · rintro mark ⟨old, eq, rfl⟩
              change old = raw ret at eq
              rw [eq]
              rfl
          · apply RecursiveEffects.Typing.request (er := emptyRow)
            · exact .lit ⟨.refl _, fun _ h => h⟩
            · exact .refl _
            · exact fun _ h => h.elim False.elim (fun e => e.elim id False.elim)
          · exact ⟨.refl _, fun _ h => h⟩
        · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
        · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
        · exact .unionElim (.refl _) (.refl _)
        · rintro mark (⟨h, outside⟩ | bad | bad) <;> try exact False.elim bad
          change mark = hidden ∨ mark = raw ret at h
          rcases h with found | rfl
          · exact found
          · exact False.elim (outside ⟨by simp [signatures, raw], fun _ => rfl⟩)
      · exact ⟨.refl _, fun _ h => h⟩
    · apply RecursiveEffects.Typing.lam (a := unit) (b := sent)
      · apply RecursiveEffects.Typing.request (er := emptyRow)
        · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
        · exact .refl _
        · exact fun _ h => h.elim False.elim (fun e => e.elim id False.elim)
      · exact ⟨.refl _, fun _ h => h⟩
    · refine ⟨.refl _, ?_⟩
      rintro mark (bad | h)
      · exact False.elim bad
      · change mark = hidden at h
        exact h.symm ▸ protectedMem

/-- The same boundary removes the shift. Both paths now have the raw
key and the outer arm discharges them. The least row is empty. -/
theorem nested_least :
    Instance (infer (α := Empty) [] (.last (nested ret scope first inner outer)))
      Empty.elim (.base .unit, emptyRow) ∧
    ∀ c, Instance (infer (α := Empty) [] (.last (nested ret scope first inner outer)))
      Empty.elim c → Comp.le (Model n Key) (.base .unit, emptyRow) c := by
  unfold nested
  let sent : CoreComp n Key := (.base .unit, fun mark => mark = raw ret)
  let brought : CoreComp n Key := (.base .unit, fun mark => mark = protect scope allowNone (raw ret))
  constructor
  · apply (run_exact ..).mpr
    refine ⟨sent, (closed _ _).mpr ?_, .unionElim (.refl _) (.refl _), ?_⟩
    · simp only [erase]
      apply RecursiveEffects.Typing.letComputed (a := sent) (b := sent)
      · apply RecursiveEffects.Typing.boundary (input := brought)
        · exact (closed _ _).mp ((invoke_exact ret scope first inner brought.2).mpr rfl)
        · exact .refl _
        · rintro mark ⟨old, eq, rfl⟩
          change old = protect scope allowNone (raw ret) at eq
          rw [eq]
          exact release_protect scope allowNone (raw ret)
      · apply RecursiveEffects.Typing.request (er := emptyRow)
        · exact .lit ⟨.refl _, fun _ h => h⟩
        · exact .refl _
        · exact fun _ h => h.elim False.elim (fun e => e.elim id False.elim)
      · exact ⟨.refl _, fun _ h => h.elim id id⟩
    · rintro mark ⟨eq, outside⟩
      change mark = raw ret at eq
      subst mark
      exact outside ⟨by simp [raw], fun _ => rfl⟩
  · intro c ok
    obtain ⟨_, _, bound⟩ := (run_exact ..).mp ok
    exact ⟨.trans (.unionRight _ _) bound.1, fun _ h => False.elim h⟩

private def rowOf {A : Type} (action : Expr 1 Nat A [] .atom) : Option (Row 1 Nat) :=
  (Projection.leastResult (infer (α := Empty) [] (.last action)) Empty.elim).map Prod.snd

#guard rowOf (run 0 (.request 0 (.lit (0 : Int)))) == some []
#guard rowOf (run 0 (.request 0 (.lit "done"))) == some []
#guard rowOf (run 0 (.letE (.request 1 (.lit (0 : Int))) (.lit 1))) == some [raw 1]
#guard rowOf (invoke 0 0 0 1) == some [protect 0 allowNone (raw 0)]
#guard rowOf (nested 0 0 0 1 2) == some []

#guard match eval (n := 1) (Key := Nat) Env.nil (run 0 (.request 0 (.lit (0 : Int)))) with
  | .pure v => (0 : Int) == v
  | _ => false
#guard match eval (n := 1) (Key := Nat) Env.nil (run 0 (.request 0 (.lit "done"))) with
  | .pure v => "done" == v
  | _ => false
#guard match eval (n := 1) (Key := Nat) Env.nil
    (run 0 (.letE (.request 1 (.lit (none : Option Int))) (.lit (some 1)))) with
  | .request mark none k =>
    mark == raw 1 && match k none with
    | .pure v => some (1 : Int) == v
    | _ => false
  | _ => false
#guard match eval (n := 1) (Key := Nat) Env.nil (nested 0 0 (0 : Int) 1 2) with
  | .pure v => (0 : Int) == v
  | _ => false

end Yulang.UnifiedInference.SubHandler
