import Yulang.QualifiedExecution

/-! §2.1 and §6. The loader supplies a trace of file identities, not
a trusted list of visible instances. Check each load against the file's
candidate sets, and check the final frontier for omitted dependencies. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Files

open DictionaryParameters

variable {File : Type}

/-- One entry per import. A missing file gives an empty list and
competing file layouts leave more than one candidate. -/
abbrev Imports (File : Type) := File → List (List File)

inductive Loaded (imports : Imports File) (root : File) : File → Prop where
  | start : Loaded imports root root
  | child {parent file} : Loaded imports root parent → [file] ∈ imports parent →
      Loaded imports root file

variable [DecidableEq File] (imports : Imports File) (root : File)

private def collect : List File → List (File × File) → Option (List File)
  | seen, [] => some seen
  | seen, (parent, file) :: rest =>
    if parent ∈ seen ∧ [file] ∈ imports parent then collect (file :: seen) rest else none

private def complete (files : List File) : Bool :=
  files.all fun f => (imports f).all fun choices =>
    match choices with
    | [x] => decide (x ∈ files)
    | _ => false

def check (trace : List (File × File)) : Option (List File) := do
  let files ← collect imports [root] trace
  guard (complete imports files)
  return files

private theorem collect_valid (trace : List (File × File)) (files seen : List File)
    (ok : collect imports seen trace = some files) (start : root ∈ seen)
    (prev : ∀ f ∈ seen, Loaded imports root f) :
    root ∈ files ∧ ∀ f ∈ files, Loaded imports root f := by
  induction trace generalizing seen with
  | nil =>
    simp [collect] at ok
    exact ok ▸ And.intro start prev
  | cons edge rest ih =>
    obtain ⟨parent,file⟩ := edge
    rw [collect] at ok
    split at ok
    · rename_i step
      apply ih _ ok (List.mem_cons_of_mem _ start)
      intro x h
      rcases List.mem_cons.mp h with rfl | m
      · exact .child (prev _ step.1) step.2
      · exact prev _ m
    · contradiction

variable {trace : List (File × File)} {files : List File}

theorem exact_files (ok : check imports root trace = some files) :
    (∀ f, f ∈ files ↔ Loaded imports root f) ∧
    ∀ f ∈ files, ∀ choices ∈ imports f, ∃ x ∈ files, choices = [x] := by
  unfold check at ok
  obtain ⟨seen, collected, next⟩ := Option.bind_eq_some_iff.mp ok
  have closed : complete imports seen = true := by
    by_cases h : complete imports seen = true
    · exact h
    simp [guard, h] at next
    cases next
  simp [guard, closed] at next
  subst files
  obtain ⟨start, valid⟩ := collect_valid imports root trace seen [root] collected
    (by simp) (by simp [Loaded.start])
  have choices : ∀ f ∈ seen, ∀ xs ∈ imports f, ∃ x ∈ seen, xs = [x] := by
    intro f mem xs edge
    have h := List.all_eq_true.mp (List.all_eq_true.mp closed _ mem) xs edge
    split at h
    · exact ⟨_, of_decide_eq_true h, rfl⟩
    · contradiction
  refine ⟨fun f => ⟨valid f, ?_⟩, choices⟩
  intro reachable
  induction reachable with
  | start => exact start
  | child _ edge ih =>
    obtain ⟨x, m, eq⟩ := choices _ ih _ edge
    exact (List.cons.inj eq).1.symm ▸ m

variable {n : Nat} {Key Atom α : Type}
variable (owner : Roles.Impl → File) (σ : Assignment n Key α)

def restrict (loaded : List File) : Assignment n Key α :=
  { σ with visible := fun i => decide (owner i ∈ loaded) && σ.visible i }

theorem order_independent {other : List File} {steps : List (File × File)}
    (a : check imports root trace = some files) (b : check imports root steps = some other) :
    restrict owner σ files = restrict owner σ other := by
  have same : ∀ i, decide (owner i ∈ files) = decide (owner i ∈ other) := by
    intro i
    simp only [decide_eq_decide, (exact_files imports root a).1, (exact_files imports root b).1]
  simp only [restrict, same]

theorem sound_of_exact [DecidableEq Key] (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (loaded : ∀ f, f ∈ files ↔ Loaded imports root f)
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) (restrict owner σ files) c)
    (inputs : EnvRel δ p Γ ctx (restrict owner σ files) env) :
    SafePrefix δ p Γ out (restrict owner σ files) c env depth ∧
    ∀ g, Reachable δ (restrict owner σ files) src.requires g →
      ∃ i, Roles.candidates (scope δ (restrict owner σ files)).cores g = [i] ∧
        Loaded imports root (owner i) ∧ σ.visible i = true := by
  obtain ⟨safe, all, _⟩ := QualifiedExecution.sound δ p Γ ctx src out
    (restrict owner σ files) c env depth valid ok typed inputs
  refine ⟨safe, fun g reached => ?_⟩
  obtain ⟨i, unique, _⟩ := (all g reached).2.2.2
  have member := (Roles.mem_candidates.mp (unique ▸ List.mem_singleton_self i :
    i ∈ Roles.candidates (scope δ (restrict owner σ files)).cores g)).1
  obtain ⟨entry,h,rfl⟩ := List.mem_map.mp member
  have allowed := (List.mem_filter.mp h).2
  simp only [restrict, Bool.and_eq_true, decide_eq_true_eq] at allowed
  exact ⟨_, unique, (loaded _).mp allowed.1, allowed.2⟩

theorem sound [DecidableEq Key] (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (loaded : check imports root trace = some files)
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) (restrict owner σ files) c)
    (inputs : EnvRel δ p Γ ctx (restrict owner σ files) env) :
    SafePrefix δ p Γ out (restrict owner σ files) c env depth ∧
    ∀ g, Reachable δ (restrict owner σ files) src.requires g →
      ∃ i, Roles.candidates (scope δ (restrict owner σ files)).cores g = [i] ∧
        Loaded imports root (owner i) ∧ σ.visible i = true :=
  sound_of_exact imports root owner σ δ p Γ ctx src out c env depth
    (exact_files imports root loaded).1 valid ok typed inputs

end Yulang.UnifiedInference.QualifiedExecution.Files
