import Yulang.JumpExpr

/-!
# The continuations of a resolved expression

A wrong or missing specialization can still stop at an invalid entry.
Here we prove agreement on every non-stuck exit, without assuming
successful execution or supplying a relation between callees. The
stack-typing theorem will rule out stuck exits, including at callees.
-/

namespace Yulang.Jump.VM.Expr
open Fresh.Interval.UnionFlow (Value Outcome)
open Replay (File lookup resolve source)

def Agree (g : Image) (goal : Outcome) (s : Status Value) :=
  ∀ n out, steps (original g) n s = .done out → out ≠ .stuck → out = goal

def resume (out : Outcome) (k : Value → Status Value) : Status Value :=
  match out with
  | .ok v => k v
  | e => .done e

theorem resume_bind (out : Outcome) (f : Value → Outcome) (k : Value → Status Value) :
    resume (out.bind f) k = resume out (fun x => resume (f x) k) := by cases out <;> rfl

variable {g : Image} {goal : Outcome} {s : State Value}

theorem Agree.after (h : Agree g goal (.live s)) : Agree g goal (original g (.live s)) :=
  fun n => h (n+1)

theorem before (h : Agree g goal (original g (.live s))) : Agree g goal (.live s) := by
  intro n out hit
  cases n with
  | zero => contradiction
  | succ k => exact h k out hit

theorem same (out : Outcome) : Agree g out (.done out) := by
  intro n result hit _
  have eq := stable (original g) (fun _ => rfl) (n := 0) (s := .done out) (result := out)
    rfl (Nat.zero_le n)
  rw [eq] at hit
  cases hit
  rfl

theorem bad : Agree g goal (.done .stuck) := by
  intro n result hit ok
  exact False.elim (ok (same _ n result hit ok))

/-- The frame's prefix and every local are preserved while temporary
operands accumulate. All local addresses are relative to the base. -/
structure Stack (outer locals vs : Array Value) : Prop where
  size : outer.size + locals.size ≤ vs.size
  read : ∀ i, i < locals.size → vs[outer.size+i]? = locals[i]?
  restore : vs.extract 0 outer.size = outer

variable {outer locals vs cells : Array Value}

theorem Stack.initial (outer locals : Array Value) : Stack outer locals (outer ++ locals) := by
  constructor
  · simp
  · intro i _
    rw [Array.getElem?_append_right (by omega)]
    simp
  · simp

theorem Stack.push (h : Stack outer locals vs) (x : Value) : Stack outer locals (vs.push x) := by
  have size := h.size
  constructor
  · simp; omega
  · intro i lt
    rw [Array.getElem?_push,ite_eq_right (by omega),h.read i lt]
  · rw [Array.extract_push]; simp [show outer.size ≤ vs.size by omega,h.restore]

structure Context where
  id : Nat
  budget : Nat
  outer : Array Value
  saved : List Frame

def Context.atPC (c : Context) (pc : Nat) (stack : Array Value) : State Value :=
  ⟨⟨c.id,pc,c.outer.size,c.budget⟩,stack,c.saved⟩

def Context.later (c : Context) (pc : Nat) (vs : Array Value) (x : Value) : Status Value :=
  .live (c.atPC pc (vs.push x))

def Context.tail (c : Context) (g : Image) (pc : Nat) :=
  follow (g.body c.id).code (g.body c.id).size pc

variable {c : Context} {pc : Nat} {rs : File}

theorem step {cmd : Instr} (hit : (g.body c.id)[pc]? = some cmd) (vs : Array Value) :
    original g (.live (c.atPC pc vs)) =
    finish plain g.resolve (c.atPC pc vs)
      (execute plain g.cells vs c.outer.size (pc+1)
        (cmd.single (fun _ => c.tail g (pc+1)))) := by
  simp only [original,Context.atPC,Body.raw,hit,Option.getD_some,Context.tail]

theorem returning {v : Value} (restore : vs.extract 0 c.outer.size = c.outer)
    (hit : (g.body c.id)[pc]? = some .ret) :
    original g (c.later pc vs v) = Typing.deliver c.outer v c.saved := by
  rw [Context.later,step hit]
  simp only [Instr.single,execute,Array.back?_push,finish,plain,Context.atPC,Array.pop_push,restore]
  cases c.saved <;> rfl

/-- The omitted continuation really does deliver the new result
to the suspended caller unchanged. The argument does not depend on
where in nested conditionals the call occurs. -/
theorem tail_ok {v : Value} (restore : vs.extract 0 c.outer.size = c.outer)
    (skip : c.tail g pc = true) (h : Agree g goal (c.later pc vs v)) :
    Agree g goal (Typing.deliver c.outer v c.saved) := by
  unfold Context.tail at skip
  generalize (g.body c.id).size = fuel at skip
  induction fuel generalizing pc with
  | zero => contradiction
  | succ n ih =>
    rw [follow] at skip
    cases hit : (g.body c.id)[pc]? with
    | none => simp [Body.code,hit] at skip
    | some op =>
      have next : Agree g goal (original g (c.later pc vs v)) := Agree.after h
      cases op <;> simp only [Body.code,Array.getElem?_map,hit,Option.map_some,Instr.control] at skip <;>
        try contradiction
      case ret => rwa [returning restore hit] at next
      case jump d =>
        rw [Context.later,step hit] at next
        exact ih next skip

def Hyp (defs : Defs) (rs : File) (cells : Array Value) (goal : Outcome) (depth : Nat) :=
  ∀ id (x : Value) (outer : Array Value) (saved : List Frame),
    (∃ e, lookup rs id = some e) →
    Agree (source rs cells) goal
      (resume (run defs cells depth (id/6) x) (fun v => Typing.deliver outer v saved)) →
    Agree (source rs cells) goal
      (.live ((Context.mk id (depth-1) outer saved).atPC 0 (outer.push x)))

/-- The same cost in logical depth for a call with and without a
saved frame. This lemma requires the induction hypothesis only for
a positive residual depth. -/
theorem invoke {defs : Defs} {slot target : Nat} {x : Value}
    (ih : c.budget ≠ 0 → Hyp defs rs cells goal c.budget)
    (fit : Fits rs c.id pc slot (call slot target))
    (restore : vs.extract 0 c.outer.size = c.outer)
    (h : Agree (source rs cells) goal
      (resume (run defs cells c.budget target x) (c.later (pc+1) vs))) :
    Agree (source rs cells) goal (c.later pc vs x) := by
  have instr : ((source rs cells).body c.id)[pc]? = some (.invoke slot) := fit.1 0 _ rfl
  apply before
  rw [step instr]
  simp only [Instr.single,execute,finish,Context.atPC,Array.back?_push,plain,id_eq]
  cases budget : c.budget with
  | zero => rw [budget] at h; exact h
  | succ n =>
    rw [show (source rs cells).resolve = resolve rs from rfl]
    cases dest : resolve rs c.id slot x.kind with
    | none => exact bad
    | some d =>
      obtain ⟨targetEq,live⟩ := fit.2 0 target rfl _ _ dest
      have recurse := ih (by omega) d x
      simp only [targetEq,budget,Nat.add_sub_cancel] at recurse h
      simp only
      by_cases skip : c.tail (source rs cells) (pc+1) = true
      · rw [ite_eq_left skip,Array.pop_push,restore]
        apply recurse _ _ live
        cases out : run defs cells (n+1) target x <;> rw [out] at h
        case ok => exact tail_ok restore skip h
        all_goals exact h
      · rw [ite_eq_right skip]
        simp only [Array.size_push,Nat.add_sub_cancel]
        exact recurse vs (⟨c.id,pc+1,c.outer.size,n+1⟩ :: c.saved) live
          (by cases out : run defs cells (n+1) target x <;> rw [out] at h <;>
                simpa [Context.later,Context.atPC,budget,resume,Typing.deliver] using h)

end Yulang.Jump.VM.Expr
