import Yulang.WindowMachine
import Yulang.SequentialAdequacy

/-!
# Erasing window boundaries preserves the unbounded sequential machine

An ordinary administrative prefix may be skipped only when an effect
crosses saved frames. The final transition and its label are exact.
Even a matching handler accounts for a real step. A forwarded request
retains all transformed signed weights and replies with the original
continuation. No equivalence on closure values is assumed.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows

open Directed OperationalTyping

variable {n : Nat} {Key Atom : Type} {a b c s : Shape} {Γ : List Shape}

mutual
def Work.root {s : Shape} : Work n Key Atom s → Job n Key Atom s
  | .value v => .value v.obj
  | .ask m d k => .ask m d k.cont
  | .eval e env => .eval e (fun i => (env i).root)
  | .fix depth rhs env => .fix depth rhs (fun i => (env i).root)
  | .code program env => .code program (fun i => (env i).root)
  | .frame p fr => .chain p.root fr.action
  | .seal p h => h.wrap p.root

def Item.obj {s : Shape} : Item n Key Atom s → Object n Key Atom s
  | .atom z => .atom z
  | .pair x y => .pair x.obj y.obj
  | .closure body env => .closure body (fun i => (env i).root)
  | .resume k => .resume k.cont

def Plain.action {a b : Shape} : Plain n Key Atom a b → Frame n Key Atom a b
  | .apply j => .apply j.root
  | .left r => .left r.root
  | .right l => .right l.obj
  | .fst => .fst
  | .snd => .snd
  | .letE body env => .letE body (fun i => (env i).root)
  | .emit key => .emit key
  | .resume k => .resume k.cont
  | .group tail env => .group tail (fun i => (env i).root)

def Wall.wrap {a b : Shape} : Wall n Key Atom a b → Job n Key Atom a → Job n Key Atom b
  | .boundary bd, j => .chain j (.boundary bd)
  | .handle key ret arm env, j => .chain j (.handle key ret arm (fun i => (env i).root))
  | .seam, j => j

def Window.wrap {a b : Shape} : Window n Key Atom a b → Job n Key Atom a → Job n Key Atom b
  | .empty, j => j
  | .push fr w, j => w.wrap (.chain j fr.action)

def Saved.wrap {a b : Shape} : Saved n Key Atom a b → Job n Key Atom a → Job n Key Atom b
  | .empty, j => j
  | .skip prev w h, j => h.wrap (w.wrap (prev.wrap j))

def Shot.cont {s : Shape} : Shot n Key Atom s → Atom → Job n Key Atom s
  | .capture f saved, z => saved.wrap (f z).root
end

def Stack.wrap {a : Shape} : Stack n Key Atom a s → Job n Key Atom a → Job n Key Atom s
  | .last w, j => w.wrap j
  | .block w h tail, j => tail.wrap (h.wrap (w.wrap j))

def State.erase : State n Key Atom s → Job n Key Atom s
  | .focus p stack => stack.wrap p.root

def Pulse.erase : Pulse n Key Atom s → Head n Key Atom s
  | .finished v => .finished v.obj
  | .request m d k => .request m d k.cont
  | .step label y => .step label y.erase

theorem erase_bind (j : Work n Key Atom s) (env : Locals n Key Atom Γ) :
    (fun {t} (i : Var (s :: Γ) t) => ((bind j env) i).root) =
      @extend n Key Atom Γ s j.root (fun i => (env i).root) := by
  funext t i
  cases i <;> rfl

theorem erase_push (fr : Plain n Key Atom a b) (stack : Stack n Key Atom b c) (j : Job n Key Atom a) :
    (stack.push fr).wrap j = stack.wrap (.chain j fr.action) := by
  cases stack <;> rfl

theorem erase_restore {b : Shape} (saved : Saved n Key Atom a b)
    (stack : Stack n Key Atom b s) (j : Job n Key Atom a) :
    (saved.restore stack).wrap j = stack.wrap (saved.wrap j) := by
  cases saved with
  | empty => rfl
  | skip prev w h => exact erase_restore prev (.block w h stack) j

theorem erase_reply (k : Shot n Key Atom a) (z : Atom) (stack : Stack n Key Atom a s) :
    (k.reply z stack).erase = stack.wrap (k.cont z) := by
  cases k
  exact erase_restore _ _ _

theorem erase_skip (k : Shot n Key Atom a) (w : Window n Key Atom a b) (h : Wall n Key Atom b c) :
    (k.skip w h).cont = fun z => h.wrap (w.wrap (k.cont z)) := by
  cases k
  rfl

theorem erase_inside (k : Shot n Key Atom a) (w : Window n Key Atom a b) :
    (k.inside w).cont = fun z => w.wrap (k.cont z) := by
  cases w <;> cases k <;> rfl

theorem erase_plain (fr : Plain n Key Atom a b) (v : Item n Key Atom a)
    (stack : Stack n Key Atom b s) :
    (runPlain fr v stack).erase = stack.wrap (accept fr.action v.obj) := by
  cases fr
  all_goals try rfl
  case' apply => cases v
  case fst => cases v; rfl
  case snd => cases v; rfl
  case emit => cases v; rfl
  case resume => cases v; exact erase_reply ..
  all_goals simp only [runPlain, State.erase, erase_push, accept,
    Plain.action, Item.obj, Work.root, call, erase_bind]

theorem erase_decode (e : Expr n Key Atom Γ s) (env : Locals n Key Atom Γ) :
    (decode env e).root = enter (fun i => (env i).root) e := by
  cases e <;> rfl

variable [DecidableEq Key]

theorem wall_step (h : Wall n Key Atom a b) {j y : Job n Key Atom a}
    {l : Label} (actual : next j = .step l y) :
    next (h.wrap j) = .step l (h.wrap y) := by
  cases h with
  | seam => exact actual
  | _ => simp only [Wall.wrap, next, actual, push]

theorem window_step {a : Shape} (w : Window n Key Atom a b) {j y : Job n Key Atom a}
    {l : Label} (actual : next j = .step l y) :
    next (w.wrap j) = .step l (w.wrap y) := by
  cases w with
  | empty => exact actual
  | push fr rest => exact window_step rest (by rw [next, actual, push])

theorem stack_step (stack : Stack n Key Atom a s) {j y : Job n Key Atom a}
    {l : Label} (actual : next j = .step l y) :
    next (stack.wrap j) = .step l (stack.wrap y) := by
  induction stack with
  | last => exact window_step _ actual
  | block _ _ _ ih => exact ih (wall_step _ (window_step _ actual))

theorem erase_bounce (v : Item n Key Atom a) (stack : Stack n Key Atom a s) :
    next (stack.wrap (.value v.obj)) = (bounce v stack).erase := by
  induction stack with
  | last w =>
    cases w with
    | empty => rfl
    | push fr w =>
      rw [bounce, Pulse.erase, erase_plain]
      exact window_step w rfl
  | block w h tail ih =>
    cases w with
    | push fr w =>
      rw [bounce, Pulse.erase, erase_plain]
      exact stack_step tail (wall_step h (window_step w rfl))
    | empty =>
      cases h with
      | seam => exact ih v
      | boundary => exact stack_step tail rfl
      | handle => rw [bounce, Pulse.erase, State.erase, Work.root, erase_bind]; exact stack_step tail rfl

/-- A prefix at depth zero contains no unfoldings since their
required depth is at least one. -/
def Refines (j : Job n Key Atom s) (pulse : Pulse n Key Atom s) :=
  ∃ x, Steps 0 j x ∧ next x = pulse.erase

theorem Refines.before {p : Pulse n Key Atom s} {j x : Job n Key Atom s}
    (tail : Refines x p) (front : Steps 0 j x) : Refines j p := by
  obtain ⟨y, rest, hit⟩ := tail
  exact ⟨y, front.append rest, hit⟩

theorem lift_steps {j y : Job n Key Atom a} (f : Job n Key Atom a → Job n Key Atom s)
    (step : ∀ {x z : Job n Key Atom a} {l}, next x = .step l z → next (f x) = .step l (f z))
    (h : Steps 0 j y) : Steps 0 (f j) (f y) := by
  induction h with
  | here => exact .here
  | step actual ok _ ih => exact .step (step actual) ok ih

theorem plain_flow (fr : Plain n Key Atom a b) (m : Occurrence n Key) (d : Atom)
    (f : Atom → Job n Key Atom a) :
    next (.chain (.ask m d f) fr.action) =
      .step .ordinary (.ask m d (fun z => .chain (f z) fr.action)) := by
  cases fr <;> rfl

theorem window_flow {a : Shape} (w : Window n Key Atom a b) (m : Occurrence n Key) (d : Atom)
    (f : Atom → Job n Key Atom a) :
    Steps 0 (w.wrap (.ask m d f)) (.ask m d (fun z => w.wrap (f z))) := by
  cases w with
  | empty => exact .here
  | push fr rest =>
    refine .step (window_step rest (plain_flow fr m d f)) (Nat.zero_le _) ?_
    exact window_flow rest m d (fun z => .chain (f z) fr.action)

theorem block_flow (w : Window n Key Atom a b) (h : Wall n Key Atom b c)
    (tail : Stack n Key Atom c s) (m : Occurrence n Key) (d : Atom)
    (f : Atom → Job n Key Atom a) :
    Steps 0 ((Stack.block w h tail).wrap (.ask m d f))
      (tail.wrap (h.wrap (.ask m d (fun z => w.wrap (f z))))) :=
  lift_steps tail.wrap (stack_step tail)
    (lift_steps h.wrap (wall_step h) (window_flow w m d f))

theorem dispatch_correct (stack : Stack n Key Atom a s) (m : Occurrence n Key) (d : Atom)
    (k : Shot n Key Atom a) :
    Refines (stack.wrap (.ask m d k.cont)) ((dispatch m k stack).act d) := by
  induction stack generalizing m with
  | last w =>
    refine ⟨_, window_flow w m d k.cont, ?_⟩
    rw [dispatch, Selection.act, Pulse.erase, erase_inside]
    rfl
  | block w h tail ih =>
    apply Refines.before (front := block_flow w h tail m d k.cont)
    cases h with
    | seam =>
      rw [dispatch]
      have rest := ih m (k.skip w .seam)
      rw [erase_skip] at rest
      exact rest
    | boundary bd =>
      rw [dispatch]
      have rest := ih (bd.transform m) (k.skip w (.boundary bd))
      rw [erase_skip] at rest
      exact rest.before (.step (stack_step tail rfl) (Nat.zero_le _) .here)
    | handle key ret arm env =>
      rw [dispatch]
      split
      · rename_i hit
        refine ⟨_, .here, ?_⟩
        rw [Selection.act, Pulse.erase, State.erase, Work.root, erase_bind, erase_bind,
          Work.root, Work.root, Item.obj, Item.obj, erase_inside]
        apply stack_step
        rw [Wall.wrap, next, next, push, route, ite_eq_left hit]
      · rename_i miss
        have rest := ih m (k.skip w (.handle key ret arm env))
        rw [erase_skip] at rest
        apply rest.before
        refine .step (l := .ordinary) (stack_step tail ?_) (Nat.zero_le _) .here
        rw [Wall.wrap, next, next, push, route, ite_eq_right miss]
        rfl

theorem advance_correct {a : Shape} (p : Work n Key Atom a) (stack : Stack n Key Atom a s) :
    Refines (stack.wrap p.root) (advance p stack) := by
  cases p with
  | value v => exact ⟨_, .here, erase_bounce v stack⟩
  | ask m d k => exact dispatch_correct stack m d k
  | eval e env =>
    refine ⟨_, .here, ?_⟩
    rw [advance, Pulse.erase, State.erase, erase_decode]
    exact stack_step stack rfl
  | fix =>
    refine ⟨_, .here, ?_⟩
    rw [advance, Pulse.erase, State.erase, Work.root, Work.root, erase_bind]
    exact stack_step stack rfl
  | code program env =>
    refine ⟨_, .here, ?_⟩
    cases program with
    | finish => exact stack_step stack rfl
    | group =>
      rw [advance, Pulse.erase, State.erase, erase_push]
      exact stack_step stack rfl
  | frame p fr =>
    have recursed := advance_correct p (stack.push fr)
    rw [erase_push] at recursed
    exact recursed
  | «seal» p h => exact advance_correct p (.block .empty h stack)
termination_by structural p

theorem simulate (x : State n Key Atom s) : Refines x.erase (step x) := by
  cases x
  exact advance_correct _ _

end Yulang.UnifiedInference.SequentialExecution.Windows
