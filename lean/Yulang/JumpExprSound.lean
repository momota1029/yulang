import Yulang.JumpExprFrame

/-!
# From expression evaluation to both machines

A continuation proof by expression structure covers all possible
operand prefixes. Induction on logical depth handles arbitrary call
graphs. The public theorem then uses the stack and entry checks to
exclude invalid execution for every admitted input.
-/

namespace Yulang.Jump.VM.Expr
open Fresh.Interval.UnionFlow (Value Outcome)
open Fresh.WordMachine (pack)
open Replay (File source measured lookup address)
variable {defs : Defs} {rs : File} {cells vs : Array Value} {locals : Array Value}
  {goal : Outcome} {c : Context} {pc j : Nat} {g : Image}

private theorem bind {out : Outcome} {k : Value → Outcome} {f l : Value → Status Value}
    (h : Agree g goal (resume (out.bind k) l))
    (next : ∀ x, Agree g goal (resume (k x) l) → Agree g goal (f x)) :
    Agree g goal (resume out f) := by
  rw [resume_bind] at h
  cases out with
  | ok x => exact next x h
  | _ => exact h

private theorem pushed {result : Outcome} (s : State Value)
    (h : Agree g goal (resume result (c.later pc vs))) (frame : s.top.body = c.id)
    (fuel : s.top.budget = c.budget) (base : s.top.base = c.outer.size)
    (saved : s.saved = c.saved) :
    Agree g goal (finish plain g.resolve s (emit id pc vs result)) := by
  cases result <;> simp only [finish,emit,frame,fuel,base,saved] <;> exact h

private theorem test {d : Nat} {x : Value}
    (hit : (g.body c.id)[pc]? = some (.test d))
    (yes : x = .bit true → Agree g goal (.live (c.atPC (pc+1) vs)))
    (no : x = .bit false → Agree g goal (.live (c.atPC d vs))) :
    Agree g goal (c.later pc vs x) := by
  apply before
  rw [step hit]
  cases x with
  | bit b =>
    cases b <;> simp only [Instr.single,execute,Array.back?_push,Array.pop_push,plain,
      Option.bind_some,finish]
    · exact no rfl
    · exact yes rfl
  | _ => simp only [Instr.single,execute,Array.back?_push,plain,
      Option.bind_some,finish]; exact bad

private theorem skip {d : Nat} {x : Value}
    (hit : (g.body c.id)[pc]? = some (.jump d))
    (h : Agree g goal (c.later d vs x)) : Agree g goal (c.later pc vs x) := by
  apply before
  rw [step hit]
  exact h

private theorem stop (a b : Block) (p : Nat) :
    (a.seq b).stop p = b.stop (a.stop p) := by simp [Block.stop,Block.seq,Nat.add_assoc]

private theorem expression (e : Term)
    (recur : c.budget ≠ 0 → Hyp defs rs cells goal c.budget)
    (stk : Stack c.outer locals vs) (scope : e.scoped locals.size = true)
    (fit : Fits rs c.id pc j (compile e pc j))
    (h : Agree (source rs cells) goal
      (resume (eval cells locals (run defs cells c.budget) e)
        (c.later ((compile e pc j).stop pc) vs))) :
    Agree (source rs cells) goal (.live (c.atPC pc vs)) := by
  induction e generalizing pc j vs with
  | literal v =>
    apply before
    rw [step (fit.first cells)]
    exact h
  | slot i =>
    apply before
    rw [step (fit.first cells)]
    have lt : i < locals.size := of_decide_eq_true scope
    simp only [Instr.single,execute,read,Context.atPC,stk.read i lt,Array.getElem?_eq_getElem lt,finish]
    simp only [eval,Array.getElem?_eq_getElem lt,Option.map_some,Option.getD_some,resume] at h
    exact h
  | cell i =>
    apply before
    rw [step (fit.first cells)]
    cases val : cells[i]? <;> simp only [Instr.single,execute,read,source,val,finish]
    · exact bad
    · simp only [eval,val,Option.map_some,Option.getD_some,resume] at h; exact h
  | unary f x ih =>
    simp only [compile] at fit
    obtain ⟨a,b⟩ := fit.split
    apply ih stk scope a
    simp only [eval,compile,stop] at h
    apply bind h
    intro v cont
    apply before
    rw [step (b.first cells)]
    simp only [Instr.single,execute,Array.back?_push,Array.pop_push,plain,id_eq]
    exact pushed _ cont rfl rfl rfl rfl
  | binary f x y left right =>
    simp only [compile] at fit
    obtain ⟨a,b⟩ := fit.split
    obtain ⟨b,op⟩ := b.split
    apply left stk (Bool.and_eq_true_iff.mp scope).1 a
    simp only [eval,compile,stop] at h
    apply bind h
    intro v cont
    apply right (stk.push v) (Bool.and_eq_true_iff.mp scope).2 b
    apply bind cont
    intro w endOp
    apply before
    rw [step (op.first cells)]
    simp only [Instr.single,execute,Array.back?_push,Array.pop_push,plain,slow]
    exact pushed _ endOp rfl rfl rfl rfl
  | call target x ih =>
    simp only [compile] at fit
    obtain ⟨a,b⟩ := fit.split
    apply ih stk scope a
    simp only [eval,compile,stop] at h
    apply bind h
    intro v cont
    exact invoke recur b stk.restore cont
  | branch cond yes no gate left right =>
    simp only [compile] at fit
    obtain ⟨a,tail⟩ := fit.split
    obtain ⟨guard,tail⟩ := tail.split
    obtain ⟨b,tail⟩ := tail.split
    obtain ⟨jump,d⟩ := tail.split
    obtain ⟨both,noOk⟩ := Bool.and_eq_true_iff.mp scope
    obtain ⟨gateOk,yesOk⟩ := Bool.and_eq_true_iff.mp both
    apply gate stk gateOk a
    simp only [eval,compile,stop] at h
    apply bind h
    intro v cont
    apply test (guard.first cells)
    · rintro rfl
      apply left stk yesOk b
      cases out : eval cells locals (run defs cells c.budget) yes <;>
        simp only [out,resume] at cont
      case ok => exact skip (jump.first cells) cont
      all_goals exact cont
    · rintro rfl
      exact right stk noOk d cont

/-- At a local boundary there are no temporary operands. A completed
binding becomes the next permanent slot. Its expression may call other
functions, abort or exhaust depth even if no later slot reads it. -/
private theorem bindings (chain : Chain)
    (recur : c.budget ≠ 0 → Hyp defs rs cells goal c.budget)
    (scope : chain.scoped locals.size = true)
    (fit : Fits rs c.id pc j (chain.compileAt pc j))
    (h : Agree (source rs cells) goal
      (resume (chain.evalAll cells (run defs cells c.budget) locals)
        (fun v => Typing.deliver c.outer v c.saved))) :
    Agree (source rs cells) goal (.live (c.atPC pc (c.outer ++ locals))) := by
  induction chain generalizing locals pc j with
  | result e =>
    obtain ⟨code,last⟩ := fit.split
    apply expression e recur (Stack.initial c.outer locals) scope code
    simp only [Chain.evalAll] at h
    cases out : eval cells locals (run defs cells c.budget) e <;> simp only [out,resume] at h
    case ok v =>
      apply before
      rw [← returning (v := v) (c := c) (Stack.initial c.outer locals).restore
        (last.first cells)] at h
      exact h
    all_goals exact h
  | bind rhs rest ih =>
    obtain ⟨code,later⟩ := fit.split
    obtain ⟨well,next⟩ := Bool.and_eq_true_iff.mp scope
    apply expression rhs recur (Stack.initial c.outer locals) well code
    rw [Chain.evalAll] at h
    apply bind h
    intro x cont
    have go := ih (locals := locals.push x) (by simpa using next) later cont
    simpa only [Context.later,Array.append_push] using go

private theorem frame (ok : check defs rs = true) (n : Nat)
    (recur : n ≠ 0 → Hyp defs rs cells goal n) :
    Hyp defs rs cells goal (n+1) := by
  intro id x outer saved live cont
  obtain ⟨entry,found⟩ := live
  obtain ⟨e,row,well,fit⟩ := linked ok found
  rw [run] at cont
  simp only [row] at cont
  let c : Context := ⟨id,n,outer,saved⟩
  have step := bindings (locals := #[x]) (c := c) e recur well fit cont
  simpa [c,Context.atPC] using step

private theorem recursive (ok : check defs rs = true) (n : Nat) :
    Hyp defs rs cells goal (n+1) := by
  induction n with
  | zero => exact frame ok 0 (by simp)
  | succ n ih => exact frame ok (n+1) fun _ => ih

theorem agreement (ok : check defs rs = true) {i : Nat} {e}
    (found : lookup rs (address i arg.kind) = some e) (budget : Nat) :
    Agree (source rs cells) (run defs cells (budget+1) i arg)
      (start (address i arg.kind) budget arg) := by
  apply recursive ok budget _ arg #[] [] ⟨_,found⟩
  rw [address_body]
  cases run defs cells (budget+1) i arg <;> exact same _

/-- The input masks come from inference. For each admitted input the
left side of execution equality is evaluated from the source alone.
The two dispatch counts bound each other, not recursion depth. -/
theorem public_inputs (ok : check defs rs = true) {count : Nat} {published : Array Replay.Signature}
    (image : Replay.check rs = true)
    (inferred : Replay.signatures rs count published = true)
    (valid : Typing.check ⟨rs,#[],List.range published.size⟩ = true)
    (i : Nat) (sig : Replay.Signature) (row : published[i]? = some sig)
    (x : Value) (budget : Nat) (store : Array Value) (input : x.kind ∈ sig.upper) :
    let out := run defs store (budget+1) i x
    out.Safe (fun b => b ∈ sig.lower ∨ sig.forwards = true ∧ b = x.kind) ∧
    ∃ n m,
      Dispatches (original (source rs store)) (start (address i x.kind) budget x) n out ∧
      Dispatches (prepared (measured rs (store.map pack)))
        (start (address i x.kind) budget (pack x)) m out ∧ m ≤ n ∧ n ≤ 3*m := by
  obtain ⟨entry,safe⟩ := Typing.public_safe image inferred valid i sig row x budget store
  obtain ⟨e,found⟩ := entry.mp input
  obtain ⟨out,n,m,orig,packed,le,ub,post⟩ := safe input
  have good : out ≠ .stuck := by intro h; subst out; contradiction
  have eq := agreement ok found budget n _ orig.1 good
  subst out
  exact ⟨post,n,m,orig,packed,le,ub⟩

end Yulang.Jump.VM.Expr
