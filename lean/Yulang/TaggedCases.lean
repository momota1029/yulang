import Yulang.CaseEvaluation
import Yulang.TaggedRows

/-!
# Constructor results of ordered cases (§3.7, §3b.4, §4.1)

A scalar scrutinee does not determine the representation of the result.
Keep the chosen writer through selection, then open it at the use site.
The comparison is against CaseEvaluation.eval, including the full log,
errors, rejected guards, bindings and fall-through.

Each successful writer carries an intended recipe for the comparison.
The decoder uses only its index and payload. No entry is required for
a body that did not run. Source resolution, the implementation of each
leaf and the compiler's production of a covering table are external.
-/
namespace Yulang.TaggedCases

open CaseValues EvaluationTrace CaseEvaluation TaggedRows

variable {F D G B E R X Y : Type}

structure Writer (F : Type) where
  expected : Recipe
  index : Nat
  slots : Slots F

def Writer.value (w : Writer F) : Value F := w.expected.restore w.slots

def Writer.valid (table : List Recipe) (w : Writer F) : Prop :=
  table[w.index]? = some w.expected ∧ w.expected.layout = w.slots.map Prod.fst

theorem Writer.valid_of_check (table : List Recipe) (w : Writer F) (actual : Recipe)
    (found : table[w.index]? = some actual)
    (layout : w.expected.layout = w.slots.map Prod.fst)
    (matched : Replay.check w.expected actual = true) : w.valid table := by
  have h : w.expected = actual := of_decide_eq_true matched
  exact ⟨h.symm ▸ found, layout⟩

/-- A common option prefix cannot hide a different nominal owner or tag.
This also applies to two nullary writers with the same unit payload. -/
theorem nominal_iff (outer left right : List Key) (a b i j : Nat) (x y : Value F) :
    enclose (outer ++ .nominal a i :: left) x =
      enclose (outer ++ .nominal b j :: right) y ↔
        a = b ∧ i = j ∧ enclose left x = enclose right y := by
  rw [TaggedRows.append, TaggedRows.append, TaggedRows.injective]
  simp [enclose]

theorem Writer.reads (table extra : List Recipe) (w : Writer F) (h : w.valid table) :
    read (table ++ extra) w.index w.slots = some w.value :=
  stable _ _ _ _ _ ((read_iff ..).mpr ⟨_, h.1, h.2, rfl⟩)

abbrev Log (E R X : Type) := Logged (Event E) R X

def change (f : X → Y) (o : Log E R X) : Log E R Y :=
  ⟨o.trace, o.result.map f⟩

private theorem change_prepend (f : X → Y) (events : List (Event E)) (o : Log E R X) :
    change f (Logged.prepend events o) = Logged.prepend events (change f o) := rfl

private theorem change_bind (f : X → Y) (a : Log E R Z) (k : Z → Log E R X) :
    change f (a.bind k) = a.bind (fun x => change f (k x)) := by
  rcases a with ⟨events, _ | _⟩ <;> rfl

variable (eqF : F → F → Bool)
  (defaults : D → Log E R (Value F))
  (guards : G → Bindings F → Log E R Bool)
  (emit : B → Bindings F → Log E R (Writer F))

def choose (v : Value F) (index : Nat) :
    List (Arm F D G B) → Log E R (Option (Writer F))
  | [] => Logged.ofResult (.ok none)
  | arm :: rest => Logged.prepend [.arm index] <|
      (testArm eqF defaults guards index arm v).bind fun matched =>
        match matched with
        | none => choose v (index + 1) rest
        | some bs => Logged.prepend [.body index] <| change some (emit arm.body bs)

def select (input : Log E R (Value F)) (arms : List (Arm F D G B)) :
    Log E R (Option (Writer F)) :=
  Logged.prepend [.scrutinee] <| input.bind fun v => choose eqF defaults guards emit v 0 arms

theorem choose_preserves (v : Value F) (i : Nat) (arms : List (Arm F D G B)) :
    change (Option.map Writer.value) (choose eqF defaults guards emit v i arms) =
      runArms eqF defaults guards (fun b bs => change Writer.value (emit b bs)) v i arms := by
  induction arms generalizing i with
  | nil => rfl
  | cons arm rest ih =>
      rw [choose, runArms, change_prepend, change_bind]
      congr 2
      funext matched
      cases matched with
      | none => exact ih (i + 1)
      | some bs =>
          simp only [change_prepend]
          cases emit arm.body bs with
          | mk events result =>
              cases result <;> simp [change, Logged.bind, Logged.ofResult, Except.map]

theorem select_preserves (input : Log E R (Value F)) (arms : List (Arm F D G B)) :
    change (Option.map Writer.value) (select eqF defaults guards emit input arms) =
      eval eqF defaults guards (fun b bs => change Writer.value (emit b bs)) input arms := by
  unfold select eval
  rw [change_prepend, change_bind]
  simp only [choose_preserves]

/-- Failure to find the selected layout is distinct from an unmatched case. -/
def decode (table : List Recipe) (o : Log E R (Option (Writer F))) :
    Option (Log E R (Option (Value F))) :=
  match o.result with
  | .error e => some ⟨o.trace, .error e⟩
  | .ok none => some ⟨o.trace, .ok none⟩
  | .ok (some w) => (read table w.index w.slots).map fun v => ⟨o.trace, .ok (some v)⟩

theorem decode_iff (table : List Recipe) (o : Log E R (Option (Writer F))) :
    decode table o = some (change (Option.map Writer.value) o) ↔
      ∀ w, o.result = .ok (some w) → read table w.index w.slots = some w.value := by
  rcases o with ⟨events, _ | (_ | w)⟩ <;> simp [decode, change, Except.map, Option.map_eq_some_iff]

theorem eval_stored (input : Log E R (Value F)) (arms : List (Arm F D G B))
    (table extra : List Recipe)
    (selected : ∀ w, (select eqF defaults guards emit input arms).result = .ok (some w) →
      w.valid table) :
    decode (table ++ extra) (select eqF defaults guards emit input arms) =
      some (eval eqF defaults guards (fun b bs => change Writer.value (emit b bs)) input arms) := by
  rw [← select_preserves, decode_iff]
  exact fun w found => w.reads table extra (selected w found)

end Yulang.TaggedCases
