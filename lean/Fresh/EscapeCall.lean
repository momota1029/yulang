import Fresh.EscapeReplay

/-! Resolved strict applications. Compute argument types inside out,
    create functions outside in, then apply them in reverse order. -/
namespace Fresh.Effect.Branch.Escape
open Machine
variable {n : Nat}

inductive Expr (n : Nat) where
  | eval (x : Term n)
  | apply (f : Source n) (arg : Expr n)

inductive Program (n : Nat) where
  | eval (code : Instr n)
  | apply (f : Image n) (arg : Program n)

def invoke (f : FunctionValue n) : Option Value → Run n
  | some v => f v
  | none => .ret none

def applyTo (arg : Run n) : Option (FunctionValue n) → Run n
  | some f => arg.bind (invoke f)
  | none => .ret none

def Expr.run : Expr n → Run n
  | .eval x => x.run {}
  | .apply f arg => f.run.bind (applyTo arg.run)

def Signature.result (f : Signature n) (arg : Summary n) : Summary n :=
  ⟨f.later.vals,f.now ++ (arg.row ++ f.later.row)⟩

inductive Typed : Expr n → Summary n → Prop where
  | eval {x : Term n} {s} : x.Typing {} s → Typed (.eval x) s
  | apply {f : Source n} {arg a s} :
    Typed arg a → f.Typing a.vals s → Typed (.apply f arg) (s.result a)

def Expr.compile : Expr n → Option (Summary n × Program n)
  | .eval x => (x.infer {}).map fun s => (s,.eval (Machine.emit x))
  | .apply f arg => do
    let (a,p) ← arg.compile
    let (s,m) ← f.compile a.vals
    return (s.result a,.apply m p)

theorem exact (x : Expr n) (s) : (∃ p, x.compile = some (s,p)) ↔ Typed x s := by
  constructor
  · induction x generalizing s with
    | eval x =>
      rintro ⟨p,h⟩
      obtain ⟨_,ok,e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact .eval ((x.exact ..).mp ok)
    | apply f arg ih =>
      rintro ⟨p,h⟩
      simp only [Expr.compile,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨⟨_,_⟩,l,⟨_,_⟩,r,e⟩ := h
      cases e
      exact .apply (ih _ ⟨_,l⟩) ((complete ..).mp ⟨_,r⟩)
  · intro h
    induction h with
    | eval t => exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,(Term.exact ..).mpr t,rfl⟩⟩
    | apply _ t ih =>
      obtain ⟨p,l⟩ := ih
      obtain ⟨m,r⟩ := (complete ..).mpr t
      exact ⟨.apply m p,by simp [Expr.compile,l,r]⟩

def Expr.Admits (x : Expr n) (u) := ∃ s, Typed x s ∧ s.Below u

theorem principal (x : Expr n) (u) :
    (∃ s p, x.compile = some (s,p) ∧ s.check u = true) ↔ x.Admits u := by
  simp only [Expr.Admits,← exact,Summary.check_exact,exists_and_right]

theorem safety {x : Expr n} {s} (ty : Typed x s) : s.OK x.run := by
  induction ty with
  | eval h => exact Term.safety _ h (by simp [Valid])
  | @apply f arg a t _ ht ih =>
    have h : ∀ v, (∃ g : FunctionValue n, v = some g ∧ ∀ x, point x ∈ a.vals →
        t.later.OK (g x)) → (a.keep t.later).OK (applyTo arg.run v) := by
      rintro _ ⟨g,rfl,good⟩
      exact ih.seq good
    apply Trace.Fits.mono (Trace.Fits.bind (safe ht) h)
    · intro o mem
      exact List.mem_append.mpr (Or.symm mem)
    · exact fun _ => id

end Fresh.Effect.Branch.Escape
