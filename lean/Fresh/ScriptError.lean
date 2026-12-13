import Fresh.EffectTrace

/-! §5.7, §8.1–4. An error arm discards its continuation. The payload
    is an index into the typed value store. A link boxes the old error
    in the payload of its target variant. None denotes a fatal exit. -/
namespace Fresh.Effect.Errors
variable {n : Nat} {α E : Type}

structure Entry (n : Nat) (E : Type) where
  event : Mark n
  build : Nat → E

abbrev Table (n : Nat) (E : Type) := List (Entry n E)

def lookup (o : Mark n) : Table n E → Option (Nat → E)
  | [] => none
  | e :: es => if o = e.event then some e.build else lookup o es

def wrap (es : Table n E) : Trace n (Option α) → Trace n (Option (Except E α))
  | .ret a => .ret (a.map Except.ok)
  | .ask o x k => match lookup o es with
    | some f => .ret (some (.error (f x)))
    | none => .ask o x fun y => wrap es (k y)

/-- Lower each entry to the ordinary shallow handler, preserving the
    surrounding handler when a different request is forwarded. -/
def arms : Table n E → Trace n (Option (Except E α)) → Trace n (Option (Except E α))
  | [], t => t
  | e :: es, t => arms es (t.handle e.event (fun _ => true) .ret
      (fun x _ => .ret (some (.error (e.build x)))))

theorem terminal (es : Table n E) (v : Option (Except E α)) : arms es (.ret v) = .ret v := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem request (es : Table n E) (o x) (k : Nat → Trace n (Option (Except E α))) :
    arms es (.ask o x k) =
      match lookup o es with
      | some f => .ret (some (.error (f x)))
      | none => .ask o x fun y => arms es (k y) := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih =>
    by_cases h : o = e.event
    · simp [arms,Trace.handle,lookup,h,terminal]
    · simp only [arms,Trace.handle,lookup,h,false_and,ite_eq_right,not_false_eq_true]
      exact ih _

theorem compile (es : Table n E) (t : Trace n (Option α)) :
    arms es (t.bind fun v => .ret (v.map Except.ok)) = wrap es t := by
  induction t with
  | ret a => exact terminal es _
  | ask o x k ih => simp only [Trace.bind,request,wrap,ih]

/-- Acceptance is tested on the original request tree. No reply
    obligations follow a caught error, even under another operation. -/
def Accept (es : Table n E) (row : Row n) (ok : α → Prop) (bad : E → Prop) :
    Trace n (Option α) → Prop
  | .ret v => ∀ a, v = some a → ok a
  | .ask o x k => match lookup o es with
    | some f => bad (f x)
    | none => row o ∧ ∀ y, Accept es row ok bad (k y)

def Result (ok : α → Prop) (bad : E → Prop) : Option (Except E α) → Prop
  | none => True
  | some (.ok a) => ok a
  | some (.error e) => bad e

theorem exact (es : Table n E) (row : Row n) (ok : α → Prop) (bad : E → Prop)
    (t : Trace n (Option α)) :
    (wrap es t).Fits row (Result ok bad) ↔ Accept es row ok bad t := by
  induction t with
  | ret v => cases v <;> simp [wrap,Trace.Fits,Result,Accept]
  | ask o x k ih =>
    rw [wrap,Accept]
    cases lookup o es <;> simp [Trace.Fits,Result,ih]

structure Link (n : Nat) (E : Type) where
  source : Mark n
  target : Entry n E
  pack : Nat → Nat

def Link.entry (l : Link n E) : Entry n E := ⟨l.source,l.target.build ∘ l.pack⟩

def promote (o : Mark n) : List (Link n E) → Option (Link n E)
  | [] => none
  | l :: ls => if o = l.source then some l else promote o ls

def up (ls : List (Link n E)) : Trace n (Option α) → Trace n (Option α)
  | .ret a => .ret a
  | .ask o x k => match promote o ls with
    | some l => .ask l.target.event (l.pack x) (fun _ => .ret none)
    | none => .ask o x fun y => up ls (k y)

theorem routes (o : Mark n) (es : Table n E) (ls : List (Link n E)) :
    lookup o (ls.map Link.entry ++ es) =
      match promote o ls with
      | none => lookup o es
      | some l => some l.entry.build := by
  induction ls with
  | nil => rfl
  | cons l ls ih => by_cases h : o = l.source <;> simp [lookup,Link.entry,promote,h,ih]

theorem member {o : Mark n} {ls : List (Link n E)} {l} (hit : promote o ls = some l) :
    l ∈ ls := by
  induction ls with
  | nil => contradiction
  | cons x xs ih =>
    rw [promote] at hit
    split at hit
    · exact List.mem_cons.mpr (.inl (Option.some.inj hit).symm)
    · exact List.mem_cons.mpr (.inr (ih hit))

/-- Catching all linked errors in one handler agrees with a separate
    up handler followed by a handler for just the target error. -/
theorem fusion (es : Table n E) (ls : List (Link n E))
    (declared : ∀ l ∈ ls, lookup l.target.event es = some l.target.build)
    (t : Trace n (Option α)) :
    wrap (ls.map Link.entry ++ es) t = wrap es (up ls t) := by
  induction t with
  | ret => rfl
  | ask o x k ih =>
    rw [wrap,up,routes]
    cases h : promote o ls with
    | some l => simp [wrap,declared l (member h),Link.entry]
    | none => simp [wrap,ih]

theorem miss (o : Mark n) (es : Table n E) :
    lookup o es = none ↔ ∀ e ∈ es, o ≠ e.event := by
  induction es with
  | nil => simp [lookup]
  | cons e es ih => by_cases h : o = e.event <;> simp [lookup,h,ih]

theorem forward (o : Mark n) (es : Table n E) (hidden : ∀ e ∈ es, o ≠ e.event)
    (x) (k : Nat → Trace n (Option α)) :
    wrap es (.ask o x k) = .ask o x (fun y => wrap es (k y)) := by
  simp [wrap,(miss o es).mpr hidden]

theorem size (es : Table n E) (ls : List (Link n E)) :
    (ls.map Link.entry ++ es).length = ls.length + es.length := by simp

end Fresh.Effect.Errors
