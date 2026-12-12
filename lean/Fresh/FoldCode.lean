import Fresh.ShallowFold
import Fresh.MonoImage

/-! Eliminate a straight-line fragment of handled requests. The handler
    state and the most recent reply are symbolic. The first request not
    handled locally prevents emission of closed scalar code. -/
namespace Fresh.Effect.Fold
variable {n : Nat}

inductive Atom where
  | input
  | lit (x : Nat)
  deriving DecidableEq, Repr

def Atom.eval (x : Nat) : Atom → Nat
  | .input => x
  | .lit y => y

structure Send (n : Nat) where
  mark : Mark n
  payload : Option Nat -- none selects the previous reply

abbrev Script (n : Nat) := List (Send n)

def run (x : Nat) : Script n → Trace n Nat
  | [] => .ret x
  | a::as => .ask a.mark (a.payload.getD x) fun v => run v as

/-- The first component of a frame is absent after a bare resumption. -/
def interpret (h : Table n) (state : Option Nat) (x : Nat) (p : Script n) :=
  match state with
  | none => run x p
  | some s => handle h s (run x p)

inductive Result (n : Nat) where
  | done (a : Atom)
  | outer (o : Mark n) (payload : Atom)

def Result.Agrees (x : Nat) (t : Trace n Nat) : Result n → Prop
  | .done a => t = .ret (a.eval x)
  | .outer o a => ∃ k, t = .ask o (a.eval x) k

def add (r : Nat × Result n) := (r.1+1,r.2)

def compile (h : Table n) (s : Option Atom) (prev : Atom) : Script n → Nat × Result n
  | [] => (0,.done prev)
  | a::as =>
    let v := (a.payload.map Atom.lit).getD prev
    match s with
    | none => (1,.outer a.mark v)
    | some state =>
      let get := Source.get (.lit 0) state v
      match h a.mark with
      | none => (1,.outer a.mark v)
      | some (.finish r) => (1,.done (get r))
      | some (.resume r) => add (compile h none (get r) as)
      | some (.wrap t r) => add (compile h (some (get t)) (get r) as)

theorem compile_cost (h : Table n) (s prev) (p : Script n) :
    (compile h s prev p).1 ≤ p.length := by
  induction p generalizing s prev with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    simp only [compile,List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · split
      · exact Nat.succ_le_succ (Nat.zero_le _)
      · exact Nat.succ_le_succ (Nat.zero_le _)
      · exact Nat.succ_le_succ (ih ..)
      · exact Nat.succ_le_succ (ih ..)

private theorem payload_eval (x prev) (p : Option Nat) :
    Atom.eval x ((p.map Atom.lit).getD prev) = p.getD (prev.eval x) := by
  cases p <;> rfl

private theorem source_eval (x s a) (r : Source) :
    Atom.eval x (r.get (.lit 0) s a) = r.get 0 (s.eval x) (a.eval x) := by
  cases r <;> rfl

theorem compile_exact (h : Table n) (s prev) (p : Script n) (x : Nat) :
    (compile h s prev p).2.Agrees x (interpret h (s.map (Atom.eval x)) (prev.eval x) p) := by
  induction p generalizing s prev with
  | nil => cases s <;> rfl
  | cons a as ih =>
    let v := (a.payload.map Atom.lit).getD prev
    cases s with
    | none =>
      simp only [compile,Result.Agrees,payload_eval,interpret,Option.map_none,run]
      exact ⟨_,rfl⟩
    | some state =>
      let get := Source.get (.lit 0) state v
      cases hit : h a.mark with
      | none =>
        simp only [compile,hit,Result.Agrees,payload_eval,interpret,Option.map_some,run,handle]
        exact ⟨_,rfl⟩
      | some arm =>
        cases arm with
        | finish r =>
          simp only [compile,hit,Result.Agrees,source_eval,payload_eval,interpret,
            Option.map_some,run,handle]
        | resume r =>
          simpa only [compile,hit,interpret,Option.map_some,Option.map_none,run,handle,
            get,v,add,source_eval,payload_eval] using ih none (get r)
        | wrap t r =>
          simpa only [compile,hit,interpret,Option.map_some,run,handle,
            get,v,add,source_eval,payload_eval] using ih (some (get t)) (get r)

def Atom.code : Atom → Mono.Code
  | .input => .one (.ret .input)
  | .lit y => .one (.ret (.const y))

def emit (h : Table n) (p : Script n) : Option Mono.Code :=
  match (compile h (some .input) .input p).2 with
  | .outer .. => none
  | .done a => some a.code

theorem emitted {h : Table n} {p : Script n} {c} (ok : emit h p = some c) (x : Nat)
    (machine : Mono.Machine) :
    ∃ y, handle h x (run x p) = .ret y ∧ c.run machine x = .ok (Int.ofNat y) := by
  have eq := compile_exact h (some .input) .input p x
  unfold emit at ok
  cases e : (compile h (some .input) .input p).2 with
  | outer => rw [e] at ok; contradiction
  | done a =>
    rw [e] at ok eq
    cases ok
    exact ⟨_,eq,by cases a <;> rfl⟩

theorem closed_iff (h : Table n) (p : Script n) (x : Nat) :
    (emit h p).isSome = true ↔ ∃ y, handle h x (run x p) = .ret y := by
  have eq := compile_exact h (some .input) .input p x
  unfold emit
  cases e : (compile h (some .input) .input p).2 with
  | done a =>
    rw [e] at eq
    exact ⟨fun _ => ⟨_,eq⟩,fun _ => rfl⟩
  | outer o a =>
    rw [e] at eq
    obtain ⟨k,hk⟩ := eq
    change handle h x (run x p) = _ at hk
    simp [hk]

end Fresh.Effect.Fold
