import Fresh.EscapeSafety

/-! The returned closure holds a code pointer and a lexical environment.
    Calling it starts a fresh deck. The caller may retain the closure and
    call it again with a different argument. -/
namespace Fresh.Effect.Branch.Escape
open Machine
variable {n : Nat}

structure ArmCode (n : Nat) where
  target : Mark n
  literal : Option Bool
  code : Instr n

structure Image (n : Nat) where
  action : Instr n
  arms : List (ArmCode n)
  normal : Instr n

def Rule.emit (r : Rule n) : ArmCode n := ⟨r.target,r.literal,Machine.emit r.body⟩

def Source.emit (p : Source n) : Image n :=
  ⟨Machine.emit p.action,p.rules.map Rule.emit,Machine.emit p.normal⟩

def Source.compile (p : Source n) (d : Domain) : Option (Signature n × Image n) := do
  let scheme ← p.infer
  let out ← scheme.atDomain d
  return (out,p.emit)

theorem complete (p : Source n) (d out) :
    (∃ m, p.compile d = some (out,m)) ↔ p.Typing d out := by
  rw [← infer_exact]
  simp [Source.compile,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,a,h,_,v,rfl,rfl⟩; exact ⟨a,h,v⟩
  · rintro ⟨a,h,v⟩; exact ⟨_,a,h,_,v,rfl,rfl⟩

structure Closure (n : Nat) where
  code : Instr n
  env : Seg.Local n

def Closure.enter (c : Closure n) (v : Value) : Seg.Config n :=
  (.eval c.code (c.env.put v),{})

def Closure.Implements (c : Closure n) (f : FunctionValue n) :=
  ∀ v, Seg.Models (c.enter v) (f v)

theorem converted (b : Term n) {γ σ} (same : Aligned (Seg.env γ) σ) :
    (Closure.mk (Machine.emit b) γ).Implements (close b σ) := by
  intro v
  simp only [Seg.Models,Closure.enter,Seg.project,Seg.control,Seg.Deck.empty_view,
    List.map_nil,Seg.put_eq]
  exact emit_exact b (same.put v)

theorem captured {r : Seg.Segment n} {k : Resume n}
    (same : ∀ i, Seg.Models (Seg.resume {} r i) (k i)) :
    Aligned (Seg.env (({} : Seg.Local n).push r)) (({} : Store n).push k) := by
  rw [Seg.push_eq]
  apply Aligned.push (by simpa [Seg.env_map] using empty n)
  intro i
  simpa only [Seg.Models,Seg.resume_exact,Seg.Deck.empty_view,List.map_nil,more_nil] using same i

inductive Event (n : Nat) where
  | stuck
  | ready (c : Closure n)
  | request (o : Mark n) (x : Nat) (r : Seg.Segment n)

def ArmCode.accepts (a : ArmCode n) (o : Mark n) (x : Nat) :=
  decide (a.target = o) && (a.literal.isNone || a.literal == some (x != 0))

def Image.dispatch (p : Image n) : Seg.Control n → Event n
  | .ret (some v) => .ready ⟨p.normal, ({} : Seg.Local n).put v⟩
  | .ask o x r =>
    match p.arms.find? (·.accepts o x) with
    | none => .request o x r
    | some a => .ready ⟨a.code,(({} : Seg.Local n).push r).put (payload x)⟩
  | _ => .stuck

def Image.observe (p : Image n) (q : Seg.Config n) (fuel : Nat) :=
  (Seg.run fuel q).map p.dispatch

theorem lookup (rs : List (Rule n)) (o x) :
    (rs.map Rule.emit).find? (·.accepts o x) =
      (rs.find? (·.accepts o x)).map Rule.emit := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [List.map_cons,List.find?_cons]
    rw [show a.emit.accepts o x = a.accepts o x from rfl,ih]
    cases a.accepts o x <;> rfl

end Fresh.Effect.Branch.Escape
