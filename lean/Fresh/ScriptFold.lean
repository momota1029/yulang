import Fresh.ScriptIteration

/-! §3c.1, §6.2. A Fold implementation chooses the order and multiplicity
    of its items. Both applications of the curried callback may suspend.
    The accumulator includes the seed even if every known call is nonempty. -/
namespace Fresh.Effect.ScriptRows.Fold
variable {n : Nat} {X A : Type}

abbrev Step (n : Nat) (X A : Type) := A → Trace n (X → Trace n A)

def advance (f : Step n X A) (a : A) (x : X) := (f a).bind fun g => g x

def run (f : Step n X A) : List X → A → Trace n A
  | [], a => .ret a
  | x :: xs, a => (advance f a x).bind (run f xs)

def Closed (f : Step n X A) (item : X → Prop) (acc : A → Prop) (row : Row n) :=
  ∀ a, acc a → ∀ x, item x → (advance f a x).Fits row acc

theorem invariant (f : Step n X A) (item : X → Prop) (acc : A → Prop) (row : Row n) :
    Closed f item acc row ↔
    ∀ xs, (∀ x ∈ xs, item x) → ∀ a, acc a → (run f xs a).Fits row acc := by
  constructor
  · intro step xs
    induction xs with
    | nil => exact fun _ _ h => h
    | cons x xs ih =>
      intro valid a seed
      have first := step a seed x (valid x (.head _))
      exact (first.bind (f := run f xs)
        (ih fun y m => valid y (.tail _ m))).mono
          (fun _ h => h.elim id id) (fun _ => id)
  · intro all a h x ok
    simpa only [run,Trace.bind_ret] using all [x] (by simp [ok]) a h

/-- Exact contract over all finite traversals and every implementation
    of the callback type, including arbitrary resumptions in either stage. -/
def Callback (f : Step n X A) (item : X → Prop) (domain output : A → Prop)
    (outer inner : Row n) :=
  ∀ a, domain a → (f a).Fits outer (fun g => ∀ x, item x → (g x).Fits inner output)

theorem sound (item : X → Prop) (seed output : A → Prop) (outer inner : Row n)
    (f : Step n X A) (ok : Callback f item (fun a => seed a ∨ output a) output outer inner)
    (xs : List X) (items : ∀ x ∈ xs, item x) (a : A) (initial : seed a) :
    (run f xs a).Fits (join outer inner) (fun u => seed u ∨ output u) := by
  let acc := fun a => seed a ∨ output a
  have step : Closed f item acc (join outer inner) := by
    intro u hu i hi
    exact ((ok u hu).bind (f := fun g => g i)
      (fun _ h => h i hi)).mono (fun _ h => Or.symm h) (fun a h => (Or.inr h : acc a))
  exact (invariant ..).mp step xs items a (.inl initial)

theorem principal (item : X → Prop) (seed domain output result : A → Prop)
    (outer inner target : Row n) (hx : ∃ x, item x) (hz : ∃ z, seed z)
    (ho : ∃ a, output a) (safe : ∀ a, seed a ∨ output a → domain a) :
    ((∀ a, seed a ∨ output a → result a) ∧ (∀ o, join outer inner o → target o)) ↔
    ∀ f, Callback f item domain output outer inner →
      ∀ xs, (∀ x ∈ xs, item x) → ∀ a, seed a → (run f xs a).Fits target result := by
  obtain ⟨x,valid⟩ := hx
  obtain ⟨z,start⟩ := hz
  obtain ⟨b,finish⟩ := ho
  constructor
  · rintro ⟨values,rows⟩ f ok xs items a initial
    exact (sound item seed output outer inner f (fun u hu => ok u (safe u hu))
      xs items a initial).mono rows values
  · intro sound
    have singleton (f) (ok : Callback f item domain output outer inner) :=
      sound f ok [x] (by simp [valid]) z start
    constructor
    · rintro a (ha | ha)
      · exact sound (fun _ => .ret fun _ => .ret b) (fun _ _ _ _ => finish)
          [] (by simp) a ha
      · exact singleton (fun _ => .ret fun _ => .ret a) (fun _ _ _ _ => ha)
    · rintro o (h | h)
      · exact (singleton (fun _ => .ask o 0 fun _ => .ret fun _ => .ret b)
          (fun _ _ => ⟨h,fun _ _ _ => finish⟩)).1
      · exact (singleton (fun _ => .ret fun _ => .ask o 0 fun _ => .ret b)
          (fun _ _ _ _ => ⟨h,fun _ => finish⟩)).1

/-- A method returning z or f (previous) receiver.field. Check the
    declaration before any substitution at a particular call site. -/
inductive Body where
  | seed
  | call (previous : Body) (field : Nat)

namespace Body

def lower : Body → List Nat → List Nat
  | .seed, tail => tail
  | .call prev i, tail => prev.lower (i :: tail)

def check (fields : Nat → Option Nat) (item : Nat) : Body → Bool
  | .seed => true
  | .call prev i => prev.check fields item && decide (fields i = some item)

theorem checked (fields : Nat → Option Nat) (item : Nat) (b : Body) :
    b.check fields item = true ↔ ∀ i ∈ b.lower [], fields i = some item := by
  suffices ∀ tail, (∀ i ∈ b.lower tail, fields i = some item) ↔
      b.check fields item = true ∧ ∀ i ∈ tail, fields i = some item by
    simpa using (this []).symm
  induction b with
  | seed => simp [check,lower]
  | call prev i ih => intro tail; simp [lower,ih,check,and_assoc]

def eval (get : Nat → X) (f : Step n X A) (a : A) : Body → Trace n A
  | .seed => .ret a
  | .call prev i => (prev.eval get f a).bind fun u => advance f u (get i)

/-- Equality of traces preserves the suffix at every resumption, even
    if an outer handler invokes that continuation more than once. -/
theorem execute (b : Body) (get : Nat → X) (f : Step n X A) (a : A) :
    run f ((b.lower []).map get) a = b.eval get f a := by
  suffices ∀ tail, run f ((b.lower tail).map get) a =
      (b.eval get f a).bind (run f (tail.map get)) by
    simpa only [List.map_nil,run,Trace.bind_ret] using this []
  induction b with
  | seed => simp [lower,eval,Trace.bind]
  | call prev i ih => intro tail; rw [lower,ih,List.map_cons,eval,Trace.assoc]; rfl

end Body
end Fresh.Effect.ScriptRows.Fold
