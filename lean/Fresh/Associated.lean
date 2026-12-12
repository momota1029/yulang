import Fresh.Qualified

namespace Fresh.Associated
open Qualified

/-- Every link binds a fresh output variable. The next goal consumes that
    variable. The last method has a fixed result or is a field projection. -/
inductive Schema where
  | last (b : Binding)
  | link (role : Nat) (tail : Schema)

structure Declarations where
  scope : Scope
  returnsValue : Nat → String → Bool

def generalizePath (d : Declarations) (last : String) : List String → Option Schema
  | [] => do
    let b ← generalize d.scope .var last
    match b with
    | .role i _ => if d.returnsValue i last then none else some (.last b)
    | .field _ => some (.last b)
  | k :: ks => do
    let i ← unique (d.scope.roles k)
    if d.returnsValue i k then
      return .link i (← generalizePath d last ks)
    else none

structure InstanceTable where
  visible : Nat → Input → List Nat
  value : Nat → Input → Nat → Input

inductive Evidence where
  | last (answer : Answer)
  | link (impl : Nat) (output : Input) (tail : Evidence)

def instantiate (w : InstanceTable) (x : Input) : Schema → Option Evidence
  | .last b => (useAt ⟨x, w.visible⟩ b).map .last
  | .link i rest => do
    let j ← unique (w.visible i x)
    let y := w.value i x j
    return .link j y (← instantiate w y rest)

/-- Definition-side relation. The final field or fixed role is frozen by
    the existing single-dot generalizer. -/
inductive Binds (d : Declarations) (last : String) : List String → Schema → Prop where
  | field : generalize d.scope .var last = some (.field s) →
      Binds d last [] (.last (.field s))
  | fixed : generalize d.scope .var last = some (.role i b) →
      d.returnsValue i last = false → Binds d last [] (.last (.role i b))
  | link : Only (d.scope.roles k) i → d.returnsValue i k = true →
      Binds d last ks s → Binds d last (k :: ks) (.link i s)

theorem binds_exact (d last ks s) :
    generalizePath d last ks = some s ↔ Binds d last ks s := by
  constructor
  · induction ks generalizing s with
    | nil =>
      cases h : generalize d.scope .var last with
      | none => simp [generalizePath, h]
      | some b =>
        cases b with
        | field => simp [generalizePath, h]; rintro rfl; exact .field h
        | role i b =>
          cases e : d.returnsValue i last <;> simp [generalizePath, h, e]
          rintro rfl; exact .fixed h e
    | cons k ks ih =>
      cases h : unique (d.scope.roles k) with
      | none => simp [generalizePath, h]
      | some i =>
        cases e : d.returnsValue i k <;> simp [generalizePath, h, e]
        simp only [Option.bind_eq_some_iff, Option.some.injEq]
        rintro ⟨t, ht, rfl⟩
        exact .link ((unique_exact _ _).mp h) e (ih _ ht)
  · intro h
    induction h with
    | field h => simp [generalizePath, h]
    | fixed h e => simp [generalizePath, h, e]
    | link hi hv _ ih => simp [generalizePath, (unique_exact _ _).mpr hi, hv, ih]

inductive Satisfies (d : Declarations) (last : String) (w : InstanceTable) :
    Input → Schema → Evidence → Prop where
  | last : Serves d.scope .var last ⟨x, w.visible⟩ a (choice b) →
      Satisfies d last w x (.last b) (.last a)
  | link : Only (w.visible i x) j → y = w.value i x j →
      Satisfies d last w y s ev → Satisfies d last w x (.link i s) (.link j y ev)

private theorem last_exact {d : Declarations} {last b}
    (h : generalize d.scope .var last = some b) (w x ev) :
    instantiate w x (.last b) = some ev ↔ Satisfies d last w x (.last b) ev := by
  constructor
  · intro ok
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact .last ((instance_exact h _ _).mp ha)
  · intro ok
    cases ok with
    | last ht => simp [instantiate, (instance_exact h _ _).mpr ht]

theorem instance_path {d last ks s} (bound : Binds d last ks s) (w x ev) :
    instantiate w x s = some ev ↔ Satisfies d last w x s ev := by
  induction bound generalizing x ev with
  | field h | fixed h _ => exact last_exact h w x ev
  | @link k i ks s _ _ _ ih =>
    constructor
    · simp only [instantiate, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq]
      rintro ⟨j, hj, tail, ht, rfl⟩
      exact .link ((unique_exact _ _).mp hj) rfl ((ih _ _).mp ht)
    · intro h
      cases h with
      | link only eq tail =>
        subst_vars
        simp [instantiate, (unique_exact _ _).mpr only, (ih _ _).mpr tail]

end Fresh.Associated
