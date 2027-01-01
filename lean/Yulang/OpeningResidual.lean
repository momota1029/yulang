import Yulang.OutputInputs
import Yulang.OpeningSlots

/-!
# Replaying the retained sources of an arithmetic output

Only the formal source list is shared. Allocating a result, opening names
and emitting edges all run again in the current context. In particular
the original arity still controls branch joins and singleton forwarding.
-/
namespace Yulang.OpeningResidual

open OutputInputs

structure Output where
  arity : Nat
  sources : List Nat

variable {ordered : List Nat → Bool} {search : List Nat → Nat → Bool}
  {S : Type} (start : Nat → S → S) (emit : Nat → Nat → S → S)

def keep (search : List Nat → Nat → Bool) (ds : List Requirement) (xs : List Nat)
    (i : Nat) : Bool :=
  !(decide (xs.length > 1) && ds.any fun d => active xs.contains d && search d.inputs i)

def compile (ordered : List Nat → Bool) (search : List Nat → Nat → Bool)
    (g : Groups) (xs : List Nat) : Output :=
  let blocked := hidden ordered search g xs
  ⟨xs.length, xs.filter fun i => !blocked.contains i⟩

/-- Equality of lists preserves order and multiplicity, even when
different formal names are bound to the same actual port. -/
theorem compile_exact (valid : ∀ row i, ordered row = true → search row i = row.contains i)
    (ds : List Requirement) (xs : List Nat) :
    compile ordered search (build ds) xs = ⟨xs.length, xs.filter (keep search ds xs)⟩ := by
  have same := List.map_eq_map_iff.mp (mask_exact valid ds xs)
  dsimp only [compile]
  congr 1
  exact List.filter_congr fun i hi => congrArg Bool.not (same i hi)

def direct (search : List Nat → Nat → Bool) (ds : List Requirement) (s : S) (xs : List Nat) : S :=
  xs.foldl (fun t i => if keep search ds xs i then emit xs.length i t else t) (start xs.length s)

def replay (s : S) (p : Output) : S :=
  p.sources.foldl (fun t i => emit p.arity i t) (start p.arity s)

theorem replay_exact (valid : ∀ row i, ordered row = true → search row i = row.contains i)
    (ds : List Requirement) (s : S) (xs : List Nat) :
    replay start emit s (compile ordered search (build ds) xs) =
      direct start emit search ds s xs := by
  rw [compile_exact valid, replay, List.foldl_filter]
  rfl

/-- One carrier index for the entire program. Each opening may begin
with different bindings and a different graph. -/
theorem instances_exact (valid : ∀ row i, ordered row = true → search row i = row.contains i)
    (ds : List Requirement) (outputs : List (List Nat)) (contexts : List S) :
    let program := outputs.map (compile ordered search (build ds))
    contexts.map (fun s => program.foldl (replay start emit) s) =
      contexts.map (fun s => outputs.foldl (direct start emit search ds) s) := by
  dsimp only
  apply List.map_congr_left
  intro s _
  rw [List.foldl_map]
  simp only [replay_exact start emit valid]

/-- C is the symbolic selection charge for the entire program.
Compilation is lazy. Each replay still pays for every retained occurrence. -/
def work (shared : Bool) (C : Nat) (program : List Output) (contexts : List S) : Nat :=
  let edges := (program.map fun p => p.sources.length).sum
  let compileOnce := if shared && !contexts.isEmpty then C else 0
  compileOnce + (contexts.map fun _ => (if shared then 0 else C) + edges).sum

theorem work_exact (C : Nat) (program : List Output) (contexts : List S) :
    let edges := (program.map fun p => p.sources.length).sum
    work false C program contexts = contexts.length * C + contexts.length * edges ∧
    work true C program contexts =
      (if contexts.isEmpty then 0 else C) + contexts.length * edges := by
  cases contexts <;> simp [work, List.map_const', List.sum_replicate_nat, Nat.mul_add,
    Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The first opening interprets the scheme directly. Only the remaining
openings share selection. This is a charge for selection and retained
edges, not for graph construction, dispatch or table allocation. -/
def delayedWork (C : Nat) (program : List Output) : List S → Nat
  | [] => 0
  | _ :: rest => C + (program.map fun p => p.sources.length).sum + work true C program rest

theorem delayedWork_exact (C : Nat) (program : List Output) (contexts : List S) :
    delayedWork C program contexts =
      min contexts.length 2 * C +
        contexts.length * (program.map fun p => p.sources.length).sum := by
  match contexts with
  | [] => simp [delayedWork]
  | [_] => simp [delayedWork, work]
  | _ :: b :: rest =>
    rw [delayedWork, (work_exact C program (b :: rest)).2]
    simp only [List.length_cons, Nat.min_eq_right (show 2 ≤ rest.length + 1 + 1 by omega),
      List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Nat.succ_mul]
    omega

/-!
The two optimizations compose even with interleaved inputs, outputs,
and work done by the recursive interpreter. A work operation may read
the latest answer and the entire state. Initializing an output and
adding a source both see the arity before selection.
-/
variable {W V : Type}

inductive Piece (W : Type) where
  | input (key : Nat)
  | work (op : W)
  | output (xs : List Nat) (init edge : Nat → W)

def requests (select : List Nat → Output) (body : List (Piece W)) :
    List (OpeningSlots.Request Nat W) :=
  body.flatMap fun
    | .input i => [.read i]
    | .work w => [.work w]
    | .output xs init edge =>
      let out := select xs
      .work (init out.arity) ::
        out.sources.flatMap fun i => [.read i, .work (edge out.arity)]

theorem fused_exact (valid : ∀ row i, ordered row = true → search row i = row.contains i)
    (m : OpeningSlots.Machine Nat W S V) (ds : List Requirement) (body : List (Piece W)) :
    let original := requests (fun xs => ⟨xs.length, xs.filter (keep search ds xs)⟩) body
    let code := OpeningSlots.compile (requests (compile ordered search (build ds)) body)
    (∀ s, OpeningSlots.run m code s [] #[] = some (OpeningSlots.direct m original s [])) ∧
      OpeningSlots.calls code = (OpeningSlots.keys original).eraseDups := by
  have selection := funext (compile_exact valid ds)
  rw [selection]
  exact ⟨OpeningSlots.exact_opening m _, OpeningSlots.calls_compile _⟩

end Yulang.OpeningResidual
