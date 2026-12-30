import Yulang.RecursiveFrames

/-!
# Bounded direct returns for recursive cases

Lower saved frames to a return label and a packet of live operands. The
block at that label accepts the packet and the child's actual result.
A stack pointer delimits the live slots. A pop leaves stale bytes in place.

The bound counts *pending returns*, excluding the current activation.
It is independent of the source language's call-depth check, which can
still charge a tail edge. Fuel counts logical sites as in RecursiveFrames.
The model assumes lossless frame layouts and checked site semantics. It
does not establish Rust memory safety, machine arithmetic or the JIT ABI.
-/
namespace Yulang.RecursiveFrames.Native

abbrev Saved (labels : Nat) (E : Type) := Fin labels × E

structure Layout (F E : Type) (labels : Nat) where
  save : F → Saved labels E
  restore : Fin labels → E → F
  roundtrip : ∀ f, restore (save f).1 (save f).2 = f

variable {T F S E : Type} {labels : Nat} (layout : Layout F E labels)

def target : Site T F → Site T (Saved labels E)
  | .enter t => .enter t
  | .resume f => .resume (layout.save f)

def emit : Action T F S → Action T (Saved labels E) S
  | .done y => .done y
  | .stop y => .stop y
  | .tail t a => .tail t a
  | .call t a f => .call t a (layout.save f)

def lower (code : Code T F S) : Code T (Saved labels E) S
  | .enter t, x => (code (.enter t) x).map (emit layout)
  | .resume (pc, env), x => (code (.resume (layout.restore pc env)) x).map (emit layout)

private theorem issue (code : Code T F S) (q : Site T F) (x : S) :
    lower layout code (target layout q) x = (code q x).map (emit layout) := by
  cases q <;> simp [target, lower, layout.roundtrip]

/-- Logical high-water mark *above* the current pointer on the visited
prefix. Returning gives the continuation one free slot. A cut never
consults a pending return. -/
def extra (code : Code T F S) : Nat → Site T F → S → List F → Nat
  | 0, _, _, _ => 0
  | fuel + 1, q, x, pending =>
    match code q x with
    | some (.call t a f) => extra code fuel (.enter t) a (f :: pending) + 1
    | some (.tail t a) => extra code fuel (.enter t) a pending
    | some (.done y) =>
      match pending with
      | [] => 0
      | f :: rest => extra code fuel (.resume f) y rest - 1
    | _ => 0

abbrev Slots (R : Type) := Nat → Option R

def write {R : Type} (slots : Slots R) (sp : Nat) (saved : R) : Slots R :=
  fun i => if i = sp then some saved else slots i

/-- The top of a nonempty stack resides one position below the pointer.
There is no premise about slots above the last live frame. -/
def Holds (slots : Slots (Saved labels E)) : List F → Prop
  | [] => True
  | f :: rest => slots rest.length = some (layout.save f) ∧ Holds slots rest

private theorem keep (slots : Slots (Saved labels E)) (saved : Saved labels E)
    (pending : List F) (sp : Nat) (b : pending.length ≤ sp) (h : Holds layout slots pending) :
    Holds layout (write slots sp saved) pending := by
  induction pending with
  | nil => trivial
  | cons f rest ih =>
    simp only [Holds] at h ⊢
    simp only [List.length_cons] at b
    exact ⟨by simpa [write, show rest.length ≠ sp by omega] using h.1, ih (by omega) h.2⟩

private theorem push (slots : Slots (Saved labels E)) (f : F) (pending : List F)
    (h : Holds layout slots pending) :
    Holds layout (write slots pending.length (layout.save f)) (f :: pending) :=
  ⟨by simp [write], keep layout slots _ pending _ (Nat.le_refl _) h⟩

/-- Each block ends by jumping to a child, jumping to the saved return
site, or exiting. Only a non-tail call allocates a slot. -/
def execute (blocks : Code T (Saved labels E) S) (capacity : Nat) :
    Nat → Site T (Saved labels E) → S → Nat → Slots (Saved labels E) → Option S
  | 0, _, _, _, _ => none
  | fuel + 1, q, x, sp, slots =>
    match blocks q x with
    | none => none
    | some (.stop y) => some y
    | some (.done y) =>
      match sp with
      | 0 => some y
      | i + 1 =>
        match slots i with
        | none => none
        | some saved => execute blocks capacity fuel (.resume saved) y i slots
    | some (.tail t a) => execute blocks capacity fuel (.enter t) a sp slots
    | some (.call t a saved) =>
      if sp < capacity then
        execute blocks capacity fuel (.enter t) a (sp + 1) (write slots sp saved)
      else none

/-- Exact agreement on every reachable block including resumed sites. A
short buffer can only reject the attempt, even with stale data in the
unused slots. Supplying the high-water mark suffices for success whenever
the checked interpreter succeeds. -/
theorem bounded (code : Code T F S) (capacity fuel : Nat) (q : Site T F) (x : S)
    (pending : List F) (slots : Slots (Saved labels E)) (b : pending.length ≤ capacity)
    (h : Holds layout slots pending) :
    execute (lower layout code) capacity fuel (target layout q) x pending.length slots =
      if pending.length + extra code fuel q x pending ≤ capacity then
        run code fuel q x pending
      else none := by
  induction fuel generalizing q x pending slots with
  | zero => simp [execute, run]
  | succ fuel ih =>
    rw [execute, issue, run, extra]
    cases op : code q x with
    | none => simp
    | some a =>
      cases a with
      | stop => simp [emit, b]
      | tail t a => exact ih (.enter t) a pending slots b h
      | done y =>
        cases pending with
        | nil => simp [emit]
        | cons f rest =>
          simp only [List.length_cons] at b
          simp only [Holds] at h
          have step := ih (.resume f) y rest slots (by omega) h.2
          simp only [target] at step
          simp only [Option.map_some, emit, List.length_cons, h.1, step]
          split <;> split <;> first | rfl | omega
      | call t a f =>
        simp only [Option.map_some, emit]
        by_cases room : pending.length < capacity
        · rw [ite_eq_left room]
          have step := ih (.enter t) a (f :: pending) _ room (push layout slots f pending h)
          simp only [target, List.length_cons] at step
          rw [step]
          split <;> split <;> first | rfl | omega
        · rw [ite_eq_right room, ite_eq_right (by omega)]

/-- At the first entry even the previous contents of slot zero are
irrelevant. Given a sufficient buffer, no native miss is introduced. -/
theorem entry (code : Code T F S) (capacity fuel : Nat) (t : T) (s : S)
    (slots : Slots (Saved labels E)) :
    execute (lower layout code) capacity fuel (.enter t) s 0 slots =
      if extra code fuel (.enter t) s [] ≤ capacity then run code fuel (.enter t) s []
      else none := by
  simpa [target] using
    bounded layout code capacity fuel (.enter t) s [] slots (Nat.zero_le _) trivial

/-- On failure discard the private packet, including any updates before
the failing edge. The fallback receives the original tree and state. -/
def dispatch (fast : Code T F S) (capacity fuel : Nat) (original : T → S → S) (t : T) (s : S) : S :=
  match execute (lower layout fast) capacity fuel (.enter t) s 0 (fun _ => none) with
  | some y => y
  | none => original t s

private theorem lift_dispatch {fast : Code T F S} {fuel : Nat} {original : T → S → S}
    {t : T} {s : S} (capacity : Nat)
    (agree : RecursiveFrames.dispatch fast fuel original t s = original t s) :
    dispatch layout fast capacity fuel original t s = original t s := by
  unfold dispatch
  rw [entry]
  by_cases room : extra fast fuel (.enter t) s [] ≤ capacity
  · rw [ite_eq_left room]
    exact agree
  · rw [ite_eq_right room]

variable {code fast : Code T F S} {n : Nat}

theorem dispatch_exact (ok : Refines fast code) (capacity fuel : Nat) (original : T → S → S)
    (t : T) (s : S) (ev : Eval code (.enter t) s (original t s) n) :
    dispatch layout fast capacity fuel original t s = original t s :=
  lift_dispatch layout capacity (RecursiveFrames.dispatch_exact ok fuel original t s ev)

theorem dispatch_cut (ok : Refines fast code) (capacity fuel : Nat) (original : T → S → S)
    (t : T) (s : S) (ev : Cut code (.enter t) s (original t s) n) :
    dispatch layout fast capacity fuel original t s = original t s :=
  lift_dispatch layout capacity (RecursiveFrames.dispatch_cut ok fuel original t s ev)

open OrderedTree InOrder Handler

variable {K V X H R A : Type}

/-- The ordered fold includes both the externally visible answer and the
handler state on ordinary returns. A cut absorbs all later entries. -/
theorem handler_order (frames : Layout (Frame K V) E labels)
    (send : Send K V X H R A) (use : Use K V X R) (check : Check K V X H R A)
    (ok : Agrees send check) (capacity fuel : Nat) (t : Tree K V) (s : X × H) :
    dispatch frames (Handler.visit check use) capacity fuel (fold (step send use)) t (.inr s) =
      (entries t).foldl (step send use) (.inr s) := by
  rw [← traversal]
  apply lift_dispatch
  rw [Handler.order send use check ok, traversal]

/-- Only the left descent retains a return frame. This bound is one on
every nonempty right spine whose left children are all empty. -/
def needed : Tree K V → Nat
  | .empty => 0
  | .node l _ _ r => max (needed l + 1) (needed r)

private def subtree : Site (Tree K V) (Frame K V) → Tree K V
  | .enter t => t
  | .resume (_, r) => r

private def Waiting (capacity : Nat) : List (Frame K V) → Prop
  | [] => True
  | (_, r) :: rest => rest.length + needed r ≤ capacity ∧ Waiting capacity rest

private theorem sufficient (check : Check K V X H R A) (use : Use K V X R)
    (capacity fuel : Nat) (q : Site (Tree K V) (Frame K V)) (x : Result A X H)
    (pending : List (Frame K V)) (h : pending.length + needed (subtree q) ≤ capacity)
    (w : Waiting capacity pending) :
    pending.length + extra (Handler.visit check use) fuel q x pending ≤ capacity := by
  induction fuel generalizing q x pending with
  | zero => rw [extra]; omega
  | succ fuel ih =>
    rw [extra]
    have space : pending.length ≤ capacity := by omega
    cases q with
    | enter t =>
      cases t with
      | empty =>
        cases pending with
        | nil => simp [Handler.visit]
        | cons f rest =>
          obtain ⟨kv, r⟩ := f
          simp only [Waiting] at w
          have sub := ih (.resume (kv, r)) x rest w.1 w.2
          simp only [Handler.visit, List.length_cons] at space ⊢
          omega
      | node l k v r =>
        simp only [subtree, needed] at h
        have sub := ih (.enter l) x (((k, v), r) :: pending)
          (by simp only [subtree, List.length_cons]; omega) ⟨by omega, w⟩
        simp only [Handler.visit, List.length_cons] at sub ⊢
        omega
    | resume f =>
      obtain ⟨kv, r⟩ := f
      rcases x with ans | ⟨z, state⟩
      · simpa [Handler.visit] using space
      cases e : check z kv state with
      | none => simpa [Handler.visit, e] using space
      | some a =>
        rcases a with ans | ⟨reply, state'⟩
        · simpa [Handler.visit, e] using space
        simpa [Handler.visit, e] using ih (.enter r) (.inr (use z kv reply, state')) pending h w

/-- The structural bound is valid even if a check rejects, fuel runs out,
or the handler stops in a branch. No calls to the handler are required to
compute it. -/
theorem handler_capacity (check : Check K V X H R A) (use : Use K V X R)
    (fuel : Nat) (t : Tree K V) (s : X × H) :
    extra (Handler.visit check use) fuel (.enter t) (.inr s) [] ≤ needed t := by
  simpa using sufficient check use (needed t) fuel (.enter t) (.inr s) []
    (by simp [subtree]) trivial

/-- With a sufficient buffer and total replies, some finite fuel bound
suffices for the native result itself to agree with the ordered fold.
The continuation after a cut need not be evaluated. -/
theorem handler_complete (frames : Layout (Frame K V) E labels) (send : Send K V X H R A)
    (use : Use K V X R) (t : Tree K V) (s : X × H) :
    ∃ n, ∀ (capacity more : Nat) (slots : Slots (Saved labels E)), needed t ≤ capacity →
      execute (lower frames (Handler.full send use)) capacity (n + more) (.enter t)
        (.inr s) 0 slots = some ((entries t).foldl (step send use) (.inr s)) := by
  have ev := Handler.derive send use t s
  rw [← traversal]
  suffices ∃ n, ∀ more, run (Handler.full send use) (n + more) (.enter t) (.inr s) [] =
      some (fold (step send use) t (.inr s)) by
    obtain ⟨n, ok⟩ := this
    refine ⟨n, fun capacity more slots room => ?_⟩
    have space : extra (Handler.full send use) (n + more) (.enter t) (.inr s) [] ≤ capacity :=
      Nat.le_trans (handler_capacity (fun x kv h => some (send x kv h)) use _ t s) room
    rw [entry, ite_eq_left space, ok]
  cases e : fold (step send use) t (.inr s) with
  | inl a =>
    rw [e] at ev
    obtain ⟨n, cut⟩ := ev
    exact ⟨n, fun more => cut_stack cut more []⟩
  | inr xh =>
    rw [e] at ev
    obtain ⟨n, ret⟩ := ev
    exact ⟨n, fun more => stack ret more []⟩

end Yulang.RecursiveFrames.Native
