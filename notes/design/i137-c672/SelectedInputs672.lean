namespace SelectedInputs672

structure Operator where
  spelling : String
  left : List Int
  right : List Int
  provider : String
  site : Nat
  deriving DecidableEq, Repr

structure Input where
  label : Nat
  source : String
  resolvedDeps : List (String × String)
  imported : List Operator
  deriving DecidableEq, Repr

def fullGate (wanted found : Input) : Bool :=
  decide (wanted.resolvedDeps = found.resolvedDeps ∧ wanted.imported = found.imported ∧
    wanted.source = found.source)

def weakView (v : Input) : Nat × String := (v.label, v.source)

def operatorPresent (v : Input) (name : String) : Bool :=
  v.imported.any (fun op => op.spelling == name)

def baseSource := "my answer = (released).render (arg)"
def sealed : Input := ⟨662, baseSource, [], []⟩
def withNamedSuffix : Input :=
  ⟨662, baseSource, [("operators.yu","pub suffix (render) 70")],
    [⟨"render", [70], [], "operators.yu", 11⟩]⟩

theorem context_inputs_exact (a b : Input) :
    fullGate a b = true ↔
      a.resolvedDeps = b.resolvedDeps ∧ a.imported = b.imported ∧ a.source = b.source := by
  simp [fullGate]

theorem retained_context_implies_effective_parse
    {Product : Type} (parse : String → List Operator → Product)
    (a b : Input) (ok : fullGate a b = true) :
    parse a.source a.imported = parse b.source b.imported := by
  obtain ⟨_,ops,raw⟩ := (context_inputs_exact a b).mp ok
  rw [ops,raw]

theorem weak_view_cannot_recover_operator_presence :
    ¬ ∃ read : (Nat × String) → String → Bool,
      ∀ v name, read (weakView v) name = operatorPresent v name := by
  rintro ⟨read, exactRead⟩
  have e : weakView sealed = weakView withNamedSuffix := rfl
  have no : read (weakView sealed) "render" = false := exactRead sealed "render"
  have yes : read (weakView withNamedSuffix) "render" = true := exactRead withNamedSuffix "render"
  rw [e,yes] at no
  contradiction

theorem same_labels_and_bytes_can_fail_context :
    weakView sealed = weakView withNamedSuffix ∧ fullGate sealed withNamedSuffix = false := by
  decide

theorem label_not_used_as_context_evidence (a b : Input) (newA newB : Nat) :
    fullGate {a with label := newA} {b with label := newB} = fullGate a b := rfl

theorem same_operator_table_does_not_authenticate_dependencies
    (a b : Input) (different : a.resolvedDeps ≠ b.resolvedDeps) :
    fullGate a b = false := by
  simp [fullGate,different]

end SelectedInputs672
#print axioms SelectedInputs672.context_inputs_exact
#print axioms SelectedInputs672.retained_context_implies_effective_parse
#print axioms SelectedInputs672.weak_view_cannot_recover_operator_presence
#print axioms SelectedInputs672.same_labels_and_bytes_can_fail_context
#print axioms SelectedInputs672.label_not_used_as_context_evidence
#print axioms SelectedInputs672.same_operator_table_does_not_authenticate_dependencies
