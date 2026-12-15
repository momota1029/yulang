import Fresh.Rule
import Yulang.UnifiedInference

/-!
§9. Resolved parser patterns. A static group reads named string slots from
one committed alternative. A named computation instead returns its own
value, possibly different from the text consumed. Both paths require
empty remaining input at the arm boundary, unlike read_prefix.
-/
namespace Yulang.UnifiedInference.Rule

open Directed OperationalTyping InfiniteOperationalCorrespondence
open InfiniteRowHygiene (BoundedBy Included residualRow emptyRow)
open RecursiveRows (SetRow)
open Fresh.Rule (Text Captures Item Parses whole)

variable {n : Nat} {Key Atom : Type} {s : Shape}

/-- Field selection has resolved names to slots. Ordered products encode
the fixed record layout, recursively, without adding a row to a leaf. -/
inductive Layout : Shape → Type
  | field (slot : Nat) : Layout .atom
  | group (a : Layout l) (b : Layout r) : Layout (.pair l r)

def Layout.typeOf {s : Shape} : Layout s → CoreType n Key
  | .field _ => .base .unit
  | .group a b => .pair a.typeOf b.typeOf

def Layout.read {s : Shape} (cs : Captures) : Layout s → Option (Value n Key Text s)
  | .field slot => cs.lookup slot
  | .group a b => do
      let x ← a.read cs
      let y ← b.read cs
      return (x, y)

def Layout.present {s : Shape} (cs : Captures) : Layout s → Prop
  | .field slot => ∃ w, cs.lookup slot = some w
  | .group a b => a.present cs ∧ b.present cs

theorem read_exact (cs : Captures) (layout : Layout s) :
    (∃ v : Value n Key Text s, layout.read cs = some v ∧
      TypeHolds layout.typeOf s v) ↔ layout.present cs := by
  induction layout with
  | field => simp [Layout.read, Layout.present, Layout.typeOf, TypeHolds]; rfl
  | group a b ia ib =>
    rw [Layout.present, ← ia, ← ib]
    simp only [Layout.read, Layout.typeOf, TypeHolds]
    cases a.read (n := n) (Key := Key) cs <;> cases b.read (n := n) (Key := Key) cs <;> simp
    constructor
    · rintro ⟨_, eq, aOk, bOk⟩
      cases eq
      exact ⟨aOk, bOk⟩
    · exact fun h => ⟨_, rfl, h⟩

def Layout.keys {s : Shape} : Layout s → List Nat
  | .field slot => [slot]
  | .group a b => a.keys ++ b.keys

/-- The declared key list is enough to validate every successful run.
A failed path need not have populated any slots. -/
theorem present_of_path {path : List Item} {input rest : Text} {cs : Captures}
    (layout : Layout s) (ok : Parses path input rest cs)
    (declared : ∀ i ∈ layout.keys, i ∈ path.filterMap Item.name) : layout.present cs := by
  have keys : cs.map Prod.fst = path.filterMap Item.name := by
    clear declared
    induction ok with
    | nil => rfl
    | cons op ops s w t u values hit tail ih =>
      cases eq : op.name <;> simp [Item.save, eq, ih]
  rw [← keys] at declared
  clear keys ok
  induction layout with
  | field slot =>
    have h := declared slot (by simp [Layout.keys])
    clear declared
    simp only [Layout.present]
    induction cs with
    | nil => simp at h
    | cons item cs ih =>
      obtain ⟨i, v⟩ := item
      refine Decidable.byCases (p := slot = i) ?_ ?_
      · intro eq
        subst i
        have same : (slot == slot) = true := decide_eq_true (Eq.refl slot)
        exact ⟨v, by simp only [List.lookup, same]⟩
      · intro eq
        rw [List.map_cons, List.mem_cons] at h
        simpa only [List.lookup, beq_eq_false_iff_ne.mpr eq] using ih (h.resolve_left eq)
  | group a b left right =>
    exact ⟨left (fun i h => declared i (by simp [Layout.keys, h])),
      right (fun i h => declared i (by simp [Layout.keys, h]))⟩

/-- The final whole-input and shape checks never restart alternation. -/
theorem group_exact (layout : Layout s) (input : Text) (paths : List (List Item)) :
    (∃ v : Value n Key Text s, (whole input paths).bind (fun cs => layout.read cs) = some v ∧
      TypeHolds layout.typeOf s v) ↔
    ∃ before p after cs, paths = before ++ p::after ∧
      (∀ q ∈ before, Fresh.Rule.seq q input = none) ∧ Parses p input [] cs ∧ layout.present cs := by
  constructor
  · rintro ⟨v, found, good⟩
    obtain ⟨cs, ok, read⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨bs, p, tail, eq, prev, parsed⟩ := (Fresh.Rule.exact _ _ _).mp ok
    exact ⟨bs,p,tail,cs,eq,prev,parsed,(read_exact cs layout).mp ⟨v,read,good⟩⟩
  · rintro ⟨bs,p,tail,cs,eq,prev,parsed,fields⟩
    rw [(Fresh.Rule.exact _ _ cs).mpr ⟨bs,p,tail,eq,prev,parsed⟩]
    exact (read_exact cs layout).mpr fields

variable [DecidableEq Key]

/-- The driver answers one visible parse operation or fails this arm.
The response includes the updated cursor. A shallow resumption is
explicitly handled again. An unrelated request keeps its own mark. -/
abbrev Driver (Key Atom : Type) := Key → Atom → Text → Option (Atom × Text)

def attempt (ops : List Key) (step : Driver Key Atom) (input : Text) :
    Computation n Key Atom Atom A → Computation n Key Atom Atom (Option A)
  | .pure v => .pure (if input.isEmpty then some v else none)
  | .request mark payload k =>
    if Capturable ops mark then
      match step mark.key payload input with
      | none => .pure none
      | some (response, rest) => attempt ops step rest (k response)
    else .request mark payload (fun r => attempt ops step input (k r))

/-- Prefix execution returns a cursor to its caller. -/
def prefixRun (ops : List Key) (step : Driver Key Atom) (input : Text) :
    Computation n Key Atom Atom A → Computation n Key Atom Atom (Option (A × Text))
  | .pure v => .pure (some (v, input))
  | .request mark payload k =>
    if Capturable ops mark then
      match step mark.key payload input with
      | none => .pure none
      | some (response, rest) => prefixRun ops step rest (k response)
    else .request mark payload (fun r => prefixRun ops step input (k r))

def finish : Option (A × Text) → Computation n Key Atom Atom (Option A)
  | none => .pure none
  | some (v, rest) => .pure (if rest.isEmpty then some v else none)

/-- The arm and prefix API differ only at the final cursor check. This
equality also covers failure and each response to a forwarded operation. -/
theorem prefix_whole (ops : List Key) (step : Driver Key Atom) (input : Text)
    (tree : Computation n Key Atom Atom A) :
    (prefixRun ops step input tree).bind finish = attempt ops step input tree := by
  induction tree generalizing input with
  | pure => rfl
  | request mark payload k ih =>
    rw [prefixRun, attempt]
    by_cases seen : Capturable ops mark
    · simp only [seen, ↓reduceIte]
      split
      · rfl
      · exact ih _ _
    · simp only [seen, ↓reduceIte, Computation.bind, ih]

/-- A successful operation can return an arbitrary transformed value.
The cursor, rather than the returned value, decides whole consumption. -/
theorem attempt_capture (ops : List Key) (step : Driver Key Atom)
    (mark : Occurrence n Key) (payload response : Atom) (input rest : Text) (value : Atom → A)
    (visible : Capturable ops mark) (moved : step mark.key payload input = some (response, rest)) :
    attempt ops step input (.request mark payload (fun x => .pure (value x))) =
      .pure (if rest.isEmpty then some (value response) else none) := by
  simp [attempt, visible, moved]

theorem attempt_bound (ops : List Key) (step : Driver Key Atom) (input : Text)
    (e : SetRow n Key) (tree : Computation n Key Atom Atom A) (valid : BoundedBy e tree) :
    BoundedBy (residualRow ops e) (attempt ops step input tree) := by
  induction tree generalizing input with
  | pure => exact trivial
  | request mark payload k ih =>
    rw [attempt]
    split
    · split
      · exact trivial
      · exact ih _ _ (valid.2 _)
    · next outside => exact ⟨⟨valid.1, outside⟩, fun r => ih r input (valid.2 r)⟩

/-- A type alone can promise no smaller row, even for a fixed input
and a fixed interpreter. Test each signed occurrence with a one-step
callback. The argument to the callback is pure unit. -/
theorem attempt_least (ops : List Key) (step : Driver Key Atom) (input : Text)
    (unit : Atom) (e r : SetRow n Key) :
    (∀ f : Value n Key Atom (.arrow .atom .atom),
      TypeHolds (.arrow (.base .unit) emptyRow (.base .unit) e) (.arrow .atom .atom) f →
      BoundedBy r (attempt ops step input (f (.pure unit)))) ↔
      Included (residualRow ops e) r := by
  constructor
  · intro all mark mem
    let f : Value n Key Atom (.arrow .atom .atom) :=
      fun _ => .request mark unit (fun x => .pure x)
    have h := all f (fun _ _ _ => ⟨⟨mem.1, fun _ => trivial⟩, fun _ => rfl⟩)
    simp only [f, attempt, mem.2, ↓reduceIte] at h
    exact h.1
  · intro incl f valid
    exact InfiniteRowHygiene.bounded_mono _ _ incl _
      (attempt_bound ops step input e _ (valid (.pure unit) trivial rfl).1)

/-- Starting from the inferred scheme of a closed named parser, every
response branch of the match obeys the residual signed row. -/
theorem inferred_attempt (ops : List Key) (step : Driver Key Atom) (input : Text)
    (unit : Atom) (e : SetRow n Key) (block : Block n Key Atom [] (.arrow .atom s))
    (ty : CoreType n Key)
    (ok : Instance (infer (α := Empty) [] block) Empty.elim
      (.arrow (.base .unit) emptyRow ty e, emptyRow)) :
    ∃ f : Value n Key Atom (.arrow .atom s), eval Env.nil (code block) = .pure f ∧
    BoundedBy (residualRow ops e) (attempt ops step input (f (.pure unit))) ∧
    AllReturns (fun result => ∀ v, result = some v → TypeHolds ty s v)
      (attempt ops step input (f (.pure unit))) := by
  have safe := sound (α := Empty) [] block Empty.elim _ Env.nil 1 ok
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩
  cases ready : eval Env.nil (code block) with
  | request mark payload k =>
    simp only [ready, SafePrefix] at safe
    exact False.elim safe.1
  | pure f =>
    refine ⟨f, rfl, ?_⟩
    simp only [ready, SafePrefix] at safe
    obtain ⟨bound, values⟩ := safe (.pure unit) trivial rfl
    refine ⟨attempt_bound ops step input e _ bound, ?_⟩
    clear bound
    generalize f (.pure unit) = tree at values ⊢
    induction tree generalizing input with
    | pure x =>
      rw [attempt, AllReturns]
      split
      · rintro v eq
        cases eq
        exact values
      · intro _ h
        contradiction
    | request mark payload k ih =>
      rw [attempt]
      split
      · split
        · intro _ h
          contradiction
        · exact ih _ _ (values _)
      · exact fun r => ih r input (values r)

end Yulang.UnifiedInference.Rule
