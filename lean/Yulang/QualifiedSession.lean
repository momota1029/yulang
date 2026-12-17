import Yulang.PreparedDeclarations
import Std.Data.HashSet.Lemmas

/-! Reuse an immutable dictionary catalog across all clients of a fixed
declaration environment. Prepare the prefix separately and remove exact
duplicates even across the cut. This is unrelated to head selection:
visibility and ambiguity are still checked against the original library. -/
namespace Yulang.UnifiedInference.QualifiedSession

open DictionaryParameters
open QualifiedExecution.PreparedDeclarations (combine)
open OperationPackets (Protocol)
open Roles (Impl)

-- Hash collisions never identify different heads, constraints or keys.
local instance : Hashable Impl := ⟨fun i => hash i.key⟩

def chunks (cut : Nat) (xs : List Impl) : List Impl × List Impl :=
  let first := Std.HashSet.ofList (xs.take cut)
  let rest := Std.HashSet.ofList (xs.drop cut)
  (first.toList, rest.toList.filter fun i => !first.contains i)

private theorem distinct (s : Std.HashSet Impl) : s.toList.Nodup :=
  List.Pairwise.imp (fun {_ _} ne eq => by subst_vars; simp at ne)
    (Std.HashSet.distinct_toList (m := s))

/-- Exactly one preparation per distinct implementation on the success
path. Hidden and unused declarations still occur in this schedule. -/
theorem once (cut : Nat) (xs : List Impl) :
    ((chunks cut xs).1 ++ (chunks cut xs).2).Nodup ∧
    ∀ i, i ∈ (chunks cut xs).1 ++ (chunks cut xs).2 ↔ i ∈ xs := by
  unfold chunks
  dsimp
  constructor
  · refine List.nodup_append.mpr ⟨distinct _, List.Pairwise.filter _ (distinct _), ?_⟩
    intro i left j right eq
    subst j
    have miss := (List.mem_filter.mp right).2
    simp at left miss
    exact miss left
  · intro i
    have both := List.mem_append (a := i) (s := xs.take cut) (t := xs.drop cut)
    rw [List.take_append_drop] at both
    by_cases h : i ∈ xs.take cut <;> simp [both, h]

variable {n : Nat} {Key Atom α : Type} [DecidableEq Key]
variable {δ : Decls n Key Atom} {p : Protocol Key Atom α} {frame : MethodFrame n p}
variable {cat : Catalog δ α} {xs ys : List Impl}

private theorem absent (ok : prepareUsing δ p frame xs = some cat) (i : Impl) (miss : i ∉ xs) :
    cat i = none := by
  induction xs generalizing cat with
  | nil => cases Option.some.inj ok; rfl
  | cons j js ih =>
    rw [prepareUsing] at ok
    obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, built, eq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj eq
    simp at miss
    obtain ⟨ne, miss⟩ := miss
    simp only [dite_eq_right (Ne.symm ne)]
    exact ih built miss

private theorem rebuild (ok : prepareUsing δ p frame xs = some cat) (sub : ys ⊆ xs) :
    ∃ rest, prepareUsing δ p frame ys = some rest ∧
      ∀ i, rest i = if i ∈ ys then cat i else none := by
  induction ys with
  | nil => exact ⟨_, rfl, fun i => by simp⟩
  | cons j js ih =>
    obtain ⟨src, out, present, body, checked, layout⟩ :=
      preparedUsing δ p frame ok j (sub (.head _))
    have compiled : compileUsing δ p frame j = some ⟨frame.layouts, frame.env, out⟩ := by
      simp [compileUsing, body, checked, layout]
    obtain ⟨tail, built, lookup⟩ := ih fun _ m => sub (.tail _ m)
    rw [prepareUsing, compiled]
    simp [built]
    intro i
    by_cases eq : j = i
    · subst i; simp [present]
    · simp [eq, Ne.symm eq, lookup]

private theorem change_order (ok : prepareUsing δ p frame xs = some cat)
    (same : ∀ i, i ∈ xs ↔ i ∈ ys) : prepareUsing δ p frame ys = some cat := by
  obtain ⟨rest, built, lookup⟩ := rebuild ok (ys := ys) (fun i m => (same i).mpr m)
  rw [built]
  apply congrArg some
  funext i
  rw [lookup]
  split
  · rfl
  · rename_i h; exact (absent ok i (fun present => h ((same i).mp present))).symm

theorem prepare_eq (same : ∀ i, i ∈ xs ↔ i ∈ ys) :
    prepareUsing δ p frame xs = prepareUsing δ p frame ys := by
  cases x : prepareUsing δ p frame xs with
  | some cat => exact (change_order x same).symm
  | none =>
    cases y : prepareUsing δ p frame ys with
    | none => rfl
    | some cat => exact x.symm.trans (change_order y fun i => (same i).symm)

variable (δ p frame)

/-- Both compilation results are shared by all clients. A failure in
either half rejects the entire session. -/
def prepareParts (parts : List Impl × List Impl) : Option (Catalog δ α) := do
  let first ← prepareUsing δ p frame parts.1
  let rest ← prepareUsing δ p frame parts.2
  return combine δ first rest

theorem prepare_exact (cut : Nat) :
    prepareParts δ p frame (chunks cut δ.library.cores) = prepareUsing δ p frame δ.library.cores :=
  (QualifiedExecution.PreparedDeclarations.prepareUsing_append δ p frame _ _).symm.trans
    (prepare_eq (once cut δ.library.cores).2)

end Yulang.UnifiedInference.QualifiedSession
