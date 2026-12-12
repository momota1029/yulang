import Fresh.NativeArm

/-! Source semantics and the first-order interface between a suspended
    handler VM and a pure compiled group. A miss leaves the wrapper
    around the continuation. A hit consumes it. -/
namespace Fresh.Mono.Native.Arm
open Fresh.Effect Branch.Machine
open Branch.Regular.Nested.Args.Source.Link
variable {n : Nat}

abbrev Result := Outcome Branch.Value
abbrev Tree (n : Nat) := Trace n Result

def finish : Option Branch.Value → Result
  | none => .stuck
  | some v => .ok v

def view (f : Decide n) (active : Bool) : Branch.Run n → Tree n
  | .ret v => .ret (finish v)
  | .ask o x k =>
    match if active then f o (x != 0) else none with
    | none => .ask o x fun i => view f active (k i)
    | some .timeout => .ret .timeout
    | some .stuck => .ret .stuck
    | some (.ok i) => view f false (k i)

def Bounded (s : Branch.Summary n) (t : Tree n) :=
  t.Fits (denotes s.row) (fun v => v.Safe (fun w => Branch.point w ∈ s.vals))

theorem bounded {s : Branch.Summary n} {t} (ok : s.OK t) {f : Decide n}
    (safe : ∀ o b, f o b ≠ some .stuck) (a) : Bounded s (view f a t) := by
  induction t generalizing a with
  | ret v => obtain ⟨x,rfl,h⟩ := ok; exact h
  | ask o x k ih =>
    rw [view]
    cases a with
    | false => exact ⟨ok.1,fun i => ih i (ok.2 i) false⟩
    | true =>
      simp only [ite_true]
      cases h : f o (x != 0) with
      | none => exact ⟨ok.1,fun i => ih i (ok.2 i) true⟩
      | some reply =>
        cases reply with
        | ok v => exact ih v (ok.2 v) false
        | timeout => trivial
        | stuck => exact False.elim (safe _ _ h)

inductive Event (n : Nat) where
  | done (x : Result)
  | request (o : Mark n) (x : Nat) (r : Seg.Segment n) (active : Bool)

def expose (a : Bool) : Seg.Control n → Event n
  | .ret v => .done (finish v)
  | .ask o x r => .request o x r a
  | _ => .done .stuck

def react (f : Decide n) (after : Nat) : Event n → Option (Event n)
  | .request o x r true =>
    match f o (x != 0) with
    | none => some (.request o x r true)
    | some .timeout => some (.done .timeout)
    | some .stuck => some (.done .stuck)
    | some (.ok i) => (Seg.run after (Seg.resume {} r i)).map (expose false)
  | e => some e

def turn (f : Decide n) (a : Bool) (q : Seg.Config n) (before after : Nat) :=
  (Seg.run before q).bind fun c => react f after (expose a c)

inductive Agrees (f : Decide n) : Event n → Tree n → Prop where
  | done {v} : Agrees f (.done v) (.ret v)
  | request {o x r a k} :
    (∀ i, ∃ t, Seg.Models (Seg.resume {} r i) t ∧ k i = view f a t) →
    Agrees f (.request o x r a) (.ask o x k)

/-- Every budget that reaches an event observes the same result,
    and some finite budget reaches it. -/
def Reaches (f : Decide n) (t : Tree n) (run : Nat → Option (Event n)) :=
  (∃ d e, run d = some e) ∧ ∀ d e, run d = some e → Agrees f e t

theorem plain (f : Decide n) {q t} (ok : Seg.Models q t) :
    Reaches f (view f false t) (fun d => (Seg.run d q).map (expose false)) := by
  constructor
  · obtain ⟨d,c,h,_⟩ := ok.finite
    exact ⟨d,expose false c,congrArg (Option.map (expose false)) h⟩
  · intro d e h
    obtain ⟨c,hit,rfl⟩ := Option.map_eq_some_iff.mp h
    cases ok.observe hit with
    | done => exact .done
    | request k =>
      rw [view]
      exact .request fun i => ⟨_,k i,rfl⟩

theorem reacts (f : Decide n) {c t} (ok : Seg.Answer c t) (a) :
    Reaches f (view f a t) (fun d => react f d (expose a c)) := by
  have fixed (e : Event n) (u : Tree n) (h : Agrees f e u) :
      Reaches f u (fun _ => some e) :=
    ⟨⟨0,e,rfl⟩,fun _ _ eq => Option.some.inj eq ▸ h⟩
  cases ok with
  | done => exact fixed _ _ .done
  | request k =>
    rename_i o x r cont
    rw [view]
    cases a with
    | false => exact fixed _ _ (.request fun i => ⟨_,k i,rfl⟩)
    | true =>
      simp only [ite_true,expose,react]
      cases f o (x != 0) with
      | none => exact fixed _ _ (.request fun i => ⟨_,k i,rfl⟩)
      | some reply =>
        cases reply with
        | ok i => exact plain f (k i)
        | timeout | stuck => exact fixed _ _ .done

theorem interaction (f : Decide n) {q t} (ok : Seg.Models q t) (a) :
    (∃ b d e, turn f a q b d = some e) ∧
      ∀ b d e, turn f a q b d = some e → Agrees f e (view f a t) := by
  constructor
  · obtain ⟨b,c,h,r⟩ := ok.finite
    obtain ⟨d,e,hit⟩ := (reacts f r a).1
    exact ⟨b,d,e,by rw [turn,h]; exact hit⟩
  · intro b d e h
    obtain ⟨c,hit,out⟩ := Option.bind_eq_some_iff.mp h
    exact (reacts f (ok.observe hit) a).2 d e out

end Fresh.Mono.Native.Arm
