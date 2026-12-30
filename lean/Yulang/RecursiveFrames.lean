import Yulang.OrderedTree

/-!
# Private continuations for recursive case analysis

A case may stop, return an accumulator, tail-call another case or save a frame
before descending. A frame packages the return site and live operands.
Resuming it can inspect the returned value to choose the next action.

The input, frames and accumulator are immutable values. A checked step
may decline but cannot perform an observable effect. Correct decoding
of cases, capture of live operands and these purity checks are premises.
Fuel counts dispatches in this model, independently of VM call depth.
-/
namespace Yulang.RecursiveFrames

inductive Site (T F : Type) where
  | enter (tree : T)
  | resume (frame : F)

inductive Action (T F S : Type) where
  | done (result : S)
  | stop (answer : S)
  | tail (child : T) (arg : S)
  | call (child : T) (arg : S) (frame : F)

abbrev Code (T F S : Type) := Site T F → S → Option (Action T F S)

variable {T F S : Type}

/-- Recursive evaluation, indexed by the number of case and return sites
executed. The continuation of a call receives the child's actual result. -/
inductive Eval (code : Code T F S) : Site T F → S → S → Nat → Prop where
  | done (h : code q x = some (.done y)) : Eval code q x y 1
  | tail (h : code q x = some (.tail t a))
      (sub : Eval code (.enter t) a y n) : Eval code q x y (n + 1)
  | call (h : code q x = some (.call t a f))
      (sub : Eval code (.enter t) a b n)
      (next : Eval code (.resume f) b y m) : Eval code q x y (n + m + 1)

/-- A handler that omits the continuation can stop while a child is
running, or after it returns and a saved frame resumes. -/
inductive Cut (code : Code T F S) : Site T F → S → S → Nat → Prop where
  | stop (h : code q x = some (.stop y)) : Cut code q x y 1
  | tail (h : code q x = some (.tail t a))
      (sub : Cut code (.enter t) a y n) : Cut code q x y (n + 1)
  | child (h : code q x = some (.call t a f))
      (sub : Cut code (.enter t) a y n) : Cut code q x y (n + 1)
  | resume (h : code q x = some (.call t a f))
      (sub : Eval code (.enter t) a b n)
      (next : Cut code (.resume f) b y m) : Cut code q x y (n + m + 1)

/-- Normal returns consume pending frames. A stop skips them all. -/
def run (code : Code T F S) : Nat → Site T F → S → List F → Option S
  | 0, _, _, _ => none
  | fuel + 1, q, x, stack =>
    match code q x with
    | none => none
    | some (.stop y) => some y
    | some (.done y) =>
      match stack with
      | [] => some y
      | f :: rest => run code fuel (.resume f) y rest
    | some (.tail t a) => run code fuel (.enter t) a stack
    | some (.call t a f) => run code fuel (.enter t) a (f :: stack)

def unwind (code : Code T F S) (fuel : Nat) (y : S) : List F → Option S
  | [] => some y
  | f :: rest => run code fuel (.resume f) y rest

variable {code fast : Code T F S} {q : Site T F} {x y : S} {n : Nat}

/-- A normally returning recursive evaluation consumes exactly its own dispatches
before handing its result to the pending continuation. -/
theorem stack (ev : Eval code q x y n) (extra : Nat) (pending : List F) :
    run code (n + extra) q x pending = unwind code extra y pending := by
  induction ev generalizing extra pending with
  | done h => cases pending <;> simp [Nat.succ_add, run, h, unwind]
  | tail h _ ih => simp [Nat.succ_add, run, h, ih]
  | call h _ _ sub next =>
    rw [Nat.succ_add, run, h, Nat.add_assoc]
    exact (sub _ _).trans (next _ _)

/-- A cut uses only the prefix's fuel. Nothing about the behavior of any
unvisited callback or saved return site is required. -/
theorem cut_stack (ev : Cut code q x y n) (extra : Nat) (pending : List F) :
    run code (n + extra) q x pending = some y := by
  induction ev generalizing extra pending with
  | stop h => simp [Nat.succ_add, run, h]
  | tail h _ ih | child h _ ih => simp [Nat.succ_add, run, h, ih]
  | resume h sub _ next =>
    rw [Nat.succ_add, run, h, Nat.add_assoc]
    exact (stack sub _ _).trans (next _ _)

/-- Successful checks must agree on the entire action, including the
saved frame. Nothing is required of a declined step. -/
def Refines (fast code : Code T F S) : Prop :=
  ∀ q x action, fast q x = some action → code q x = some action

theorem replay (ok : Refines fast code) (fuel extra : Nat) (pending : List F)
    (success : run fast fuel q x pending = some y) :
    run code (fuel + extra) q x pending = some y := by
  induction fuel generalizing q x pending with
  | zero => simp [run] at success
  | succ fuel ih =>
    rw [run] at success
    rw [Nat.succ_add, run]
    cases h : fast q x with
    | none => simp [h] at success
    | some a =>
      rw [h] at success
      rw [ok _ _ _ h]
      cases a with
      | stop _ => exact success
      | done z =>
        cases pending with
        | nil => exact success
        | cons _ _ => exact ih _ success
      | tail _ _ => exact ih _ success
      | call _ _ _ => exact ih _ success

def dispatch (fast : Code T F S) (fuel : Nat) (original : T → S → S) (t : T) (s : S) : S :=
  match run fast fuel (.enter t) s [] with
  | some y => y
  | none => original t s

private theorem dispatch_of_run (ok : Refines fast code) (fuel : Nat) (original : T → S → S)
    (t : T) (s : S) (ev : run code (n + fuel) (.enter t) s [] = some (original t s)) :
    dispatch fast fuel original t s = original t s := by
  unfold dispatch
  cases h : run fast fuel (.enter t) s [] with
  | none => rfl
  | some v =>
    have e := replay ok fuel n [] h
    rw [Nat.add_comm, ev] at e
    exact (Option.some.inj e).symm

/-- Even a late rejection restarts at the initial tree and accumulator.
It suffices to have a source derivation for this input. -/
theorem dispatch_exact (ok : Refines fast code) (fuel : Nat) (original : T → S → S)
    (t : T) (s : S) (ev : Eval code (.enter t) s (original t s) n) :
    dispatch fast fuel original t s = original t s :=
  dispatch_of_run ok fuel original t s (stack ev fuel [])

/-- A rejected prefix exposes no requests. On success the whole effect
of the prefix, including the terminal answer, must agree. -/
theorem dispatch_cut (ok : Refines fast code) (fuel : Nat) (original : T → S → S)
    (t : T) (s : S) (ev : Cut code (.enter t) s (original t s) n) :
    dispatch fast fuel original t s = original t s :=
  dispatch_of_run ok fuel original t s (cut_stack ev fuel [])

namespace InOrder
open OrderedTree

variable {K V : Type}

abbrev Frame (K V : Type) := (K × V) × Tree K V

/-- The frame holds the entry and untouched right subtree while the
left subtree runs. After the callback, the right call is in tail position. -/
def visit (step : S → K × V → Option S) : Code (Tree K V) (Frame K V) S
  | .enter .empty, s => some (.done s)
  | .enter (.node l k v r), s => some (.call l s ((k, v), r))
  | .resume (kv, r), s => (step s kv).map (.tail r ·)

def full (step : S → K × V → S) := visit (fun s kv => some (step s kv))

/-- A binary tree with n entries has n+1 empty children, n descents
and n callback sites. No ordering or balance premise is needed. -/
theorem derive (step : S → K × V → S) (t : Tree K V) (s : S) :
    Eval (full step) (.enter t) s (fold step t s) (3 * Update.count t + 1) := by
  induction t generalizing s with
  | empty => exact .done rfl
  | node l k v r ihl ihr =>
    rw [Update.count, show 3 * (1 + Update.count l + Update.count r) + 1 =
      (3 * Update.count l + 1) + ((3 * Update.count r + 1) + 1) + 1 by omega]
    exact .call rfl (ihl s) (.tail rfl (ihr _))

theorem run_order (step : S → K × V → S) (t : Tree K V) (s : S) (extra : Nat) :
    run (full step) (3 * Update.count t + 1 + extra) (.enter t) s [] =
      some ((entries t).foldl step s) := by
  rw [stack (derive step t s), unwind, traversal]

/-- The callback may depend on the accumulator and need not commute.
In particular, the accumulator can record the sequence of visited entries. -/
theorem order (step : S → K × V → S) (check : S → K × V → Option S)
    (correct : ∀ s kv y, check s kv = some y → step s kv = y)
    (fuel : Nat) (t : Tree K V) (s : S) :
    dispatch (visit check) fuel (fold step) t s = (entries t).foldl step s := by
  have ok : Refines (visit check) (full step) := by
    rintro (t | ⟨kv, r⟩) z action h
    · cases t <;> exact h
    · cases e : check z kv with
      | none => simp [visit, e] at h
      | some y => simpa [full, visit, e, correct _ _ _ e] using h
  exact (dispatch_exact ok fuel (fold step) t s (derive step t s)).trans (traversal step t s)

end InOrder

namespace Handler
open OrderedTree InOrder

variable {K V X H R A : Type}

/-- The outer sum distinguishes a terminal answer from a live value and
handler state. At a request the live value is a reply. A reply invokes
the rest of the callback once, carrying a fresh private state. -/
abbrev Result (A X H : Type) := Sum A (X × H)
abbrev Send (K V X H R A : Type) := X → K × V → H → Result A R H
abbrev Use (K V X R : Type) := X → K × V → R → X

variable (send : Send K V X H R A) (use : Use K V X R)

/-- Reference semantics on the ordered entries. A cut is absorbing. -/
def step : Result A X H → K × V → Result A X H
  | .inl a, _ => .inl a
  | .inr (x, h), kv =>
    match send x kv h with
    | .inl a => .inl a
    | .inr (reply, h') => .inr (use x kv reply, h')

theorem stopped (a : A) (t : Tree K V) :
    fold (step send use) t (.inl a) = .inl a := by
  induction t <;> simp_all [fold, step]

/-- A refused check differs from a checked decision to stop. -/
abbrev Check (K V X H R A : Type) := X → K × V → H → Option (Result A R H)

def visit (check : Check K V X H R A) (use : Use K V X R) :
    Code (Tree K V) (Frame K V) (Result A X H)
  | .enter .empty, s => some (.done s)
  | .enter (.node l k v r), s => some (.call l s ((k, v), r))
  | .resume (kv, r), .inr (x, h) =>
    match check x kv h with
    | none => none
    | some (.inl a) => some (.stop (.inl a))
    | some (.inr (reply, h')) => some (.tail r (.inr (use x kv reply, h')))
  | .resume _, .inl _ => none

def full := visit (fun x kv h => some (send x kv h)) use

def Derives (code : Code (Tree K V) (Frame K V) (Result A X H))
    (t : Tree K V) (s : X × H) : Result A X H → Prop
  | .inl a => ∃ n, Cut code (.enter t) (.inr s) (.inl a) n
  | .inr z => ∃ n, Eval code (.enter t) (.inr s) (.inr z) n

/-- A cut in the left subtree consumes neither the node nor its right
subtree. A cut at the node occurs after the left effects and before the
right ones. A single reply carries the updated state into the right child. -/
theorem derive (t : Tree K V) (s : X × H) :
    Derives (full send use) t s (fold (step send use) t (.inr s)) := by
  induction t generalizing s with
  | empty => exact ⟨1, .done rfl⟩
  | node l k v r ihl ihr =>
    have sub := ihl s
    rw [fold]
    cases e : fold (step send use) l (.inr s) with
    | inl a =>
      rw [e] at sub
      obtain ⟨n, cut⟩ := sub
      rw [step, stopped]
      exact ⟨n + 1, .child rfl cut⟩
    | inr xh =>
      obtain ⟨x, h⟩ := xh
      rw [e] at sub
      obtain ⟨n, left⟩ := sub
      rw [step]
      cases d : send x (k, v) h with
      | inl a =>
        rw [stopped]
        exact ⟨n + 1 + 1, .resume rfl left (.stop (by simp [full, visit, d]))⟩
      | inr yh =>
        obtain ⟨y, h'⟩ := yh
        have right := ihr (use x (k, v) y, h')
        have edge : full send use (.resume ((k, v), r)) (.inr (x, h)) =
            some (.tail r (.inr (use x (k, v) y, h'))) := by simp [full, visit, d]
        cases z : fold (step send use) r (.inr (use x (k, v) y, h')) with
        | inl a =>
          rw [z] at right
          obtain ⟨m, cut⟩ := right
          exact ⟨n + (m + 1) + 1, .resume rfl left (.tail edge cut)⟩
        | inr b =>
          rw [z] at right
          obtain ⟨m, ret⟩ := right
          exact ⟨n + (m + 1) + 1, .call rfl left (.tail edge ret)⟩

/-- Only checked sends need to agree. The reply and the new state are
compared together, and a stop must agree on its final answer. -/
def Agrees (check : Check K V X H R A) : Prop :=
  ∀ x kv h result, check x kv h = some result → send x kv h = result

theorem refines (check : Check K V X H R A) (ok : Agrees send check) :
    Refines (visit check use) (full send use) := by
  rintro (t | ⟨kv, r⟩) s action h
  · cases t <;> exact h
  · rcases s with a | ⟨x, state⟩
    · exact h
    cases e : check x kv state with
    | none => simp [visit, e] at h
    | some result => simpa [full, visit, e, ok _ _ _ _ e] using h

/-- The check is for this invocation's bindings. A rejected prefix
restarts with both the initial accumulator and the initial handler state. -/
theorem order (check : Check K V X H R A) (ok : Agrees send check)
    (fuel : Nat) (t : Tree K V) (s : X × H) :
    dispatch (visit check use) fuel (fold (step send use)) t (.inr s) =
      (entries t).foldl (step send use) (.inr s) := by
  have ev := derive send use t s
  have same := refines send use check ok
  refine Eq.trans ?_ (traversal (step send use) t (.inr s))
  cases res : fold (step send use) t (.inr s) with
  | inl a =>
    rw [res] at ev
    obtain ⟨_, cut⟩ := ev
    rw [← res] at cut ⊢
    exact dispatch_cut same fuel _ t _ cut
  | inr z =>
    rw [res] at ev
    obtain ⟨_, ret⟩ := ev
    rw [← res] at ret ⊢
    exact dispatch_exact same fuel _ t _ ret

/-- Reuse the same checked code with fresh seeds and fuel. Even if the
trees coincide, distinguishability of the two outcomes is preserved. -/
theorem reuse (check : Check K V X H R A) (ok : Agrees send check)
    (fuel fuel' : Nat) (t t' : Tree K V) (s s' : X × H) :
    (dispatch (visit check use) fuel (fold (step send use)) t (.inr s) ≠
     dispatch (visit check use) fuel' (fold (step send use)) t' (.inr s')) ↔
    (entries t).foldl (step send use) (.inr s) ≠
    (entries t').foldl (step send use) (.inr s') := by
  rw [order send use check ok, order send use check ok]

end Handler
end Yulang.RecursiveFrames
