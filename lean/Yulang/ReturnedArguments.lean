import Fresh.ScriptCapturedCall

/-!
# Calling a recursively returned function (§3.4)

After resolving a finite table of returned closures, each arm has a prefix of
ordinary strict parameters. No body code runs between those binders. Stop at
the first other stage, even if some alternative accepts more strict arguments.

The first layer compares incremental application with gathering the remaining
arguments in source order. Effects in the arguments are retained. The second
layer uses the completed table and the finite bodies of CapturedCall. The
last layer justifies sorting the register moves for a closure and its argument
fields together. Extraction of the table, binder classification, allocation of
private slots, and compilation of the bodies are premises.
-/
namespace Yulang.ReturnedArguments
open Fresh Fresh.Effect Fresh.ScriptHandler Fresh.ScriptEscape
open Fresh.ScriptEscape.Reentry Fresh.ScriptEscape.CapturedCall

variable {α X Y V : Type} {n : Nat}

/-- Widths count through the first application, which is always performed.
The caller never batches a stage beyond the common strict prefix. -/
def width : List Nat → Nat
  | [] => 1
  | [s] => max 1 s
  | s :: t :: ts => min (max 1 s) (width (t :: ts))

theorem positive (ss : List Nat) : 0 < width ss := by
  induction ss with
  | nil => simp [width]
  | cons s ss ih =>
    cases ss with
    | nil => rw [width]; omega
    | cons => rw [width]; omega

theorem width_iff {ss : List Nat} (arms : ss ≠ []) (k : Nat) :
    k ≤ width ss ↔ ∀ s ∈ ss, k ≤ max 1 s := by
  induction ss with
  | nil => contradiction
  | cons s ss ih =>
    cases ss with
    | nil => simp [width]
    | cons t ts => simp only [width, Nat.le_min, ih (by simp), List.forall_mem_cons]

/-- A supplier can perform an arbitrary sequence of requests before
producing its value. Later suppliers may use earlier arguments. -/
abbrev Supplier (n : Nat) (X : Type) := List X → Trace n X

def gather (xs : List X) : List (Supplier n X) → Trace n (List X)
  | [] => .ret xs
  | arg :: args => (arg xs).bind fun x => gather (xs ++ [x]) args

theorem gather_append (xs : List X) (a b : List (Supplier n X)) :
    gather xs (a ++ b) = (gather xs a).bind (fun ys => gather ys b) := by
  induction a generalizing xs with
  | nil => rfl
  | cons y ys ih => simp only [List.cons_append, gather, Trace.assoc, ih]

inductive Result (X Y : Type) where
  | waiting (saved : List X)
  | returned (value : Y)

/-- Apply one stage at a time, ending at or before the common width. -/
def supply (size : Nat) (run : List X → Trace n Y) (saved : List X) :
    List (Supplier n X) → Trace n (Result X Y)
  | [] => if saved.length < size then .ret (.waiting saved)
          else (run saved).bind (fun y => .ret (.returned y))
  | arg :: args => (arg saved).bind fun x => supply size run (saved ++ [x]) args

theorem undersupplied (size : Nat) (run : List X → Trace n Y) (xs : List X)
    (args : List (Supplier n X)) (short : xs.length + args.length < size) :
    supply size run xs args = (gather xs args).bind (fun ys => .ret (.waiting ys)) := by
  induction args generalizing xs with
  | nil => simp [supply, gather, Trace.bind, show xs.length < size by simpa using short]
  | cons a rest ih =>
    rw [supply, gather, Trace.assoc]
    apply congrArg (Trace.bind (a xs))
    funext x
    apply ih
    simp only [List.length_cons, List.length_append, List.length_nil] at short ⊢
    omega

theorem saturated (size : Nat) (run : List X → Trace n Y) (xs : List X)
    (args : List (Supplier n X)) (full : xs.length + args.length = size) :
    supply size run xs args =
      ((gather xs args).bind run).bind (fun y => .ret (.returned y)) := by
  induction args generalizing xs with
  | nil => simp [supply, gather, Trace.bind, show xs.length = size by simpa using full]
  | cons a rest ih =>
    rw [supply, gather, Trace.assoc, Trace.assoc]
    apply congrArg (Trace.bind (a xs))
    funext x
    have step := ih (xs ++ [x]) (by
      simp only [List.length_cons, List.length_append, List.length_nil] at full ⊢
      omega)
    rwa [Trace.assoc] at step

/-- A saved prefix can be resumed without rerunning an argument. -/
def resume (size : Nat) (run : List X → Trace n Y) (args : List (Supplier n X)) :
    Result X Y → Trace n (Result X Y)
  | .waiting xs => supply size run xs args
  | .returned y => .ret (.returned y)

theorem resume_append (size : Nat) (run : List X → Trace n Y) (xs : List X)
    (a b : List (Supplier n X)) (short : xs.length + a.length < size) :
    (supply size run xs a).bind (resume size run b) = supply size run xs (a ++ b) := by
  induction a generalizing xs with
  | nil => simp [supply, resume, Trace.bind, show xs.length < size by simpa using short]
  | cons arg args ih =>
    rw [List.cons_append, supply, Trace.assoc, supply]
    apply congrArg (Trace.bind (arg xs))
    funext x
    apply ih
    simp only [List.length_cons, List.length_append, List.length_nil] at short ⊢
    omega

/-- The prescribed order can be split at any earlier partial application.
The closure's tag determines a single body, also on recursive re-entry.
Equality is of traces, including the continuations for every response. -/
theorem dispatch (w : Window V) (r : Contract n) (f : Function n α (List X) Y V)
    (ok : ∀ tag ∈ r.table.complete, (f.body tag).valid r.latent)
    (miss : Closure α → List X → Trace n Y) (c : Closure α) (hit : r.member c)
    (ss : List Nat) (xs : List X) (a b : List (Supplier n X))
    (full : xs.length + (a ++ b).length = width ss) :
    supply (width ss) (linked r.table (f.code w (staged w)) miss c) xs (a ++ b) =
      (((gather xs a).bind (fun ys => gather ys b)).bind
        (direct (f.code w (localCells w)) c)).bind (fun y => .ret (.returned y)) := by
  rw [saturated _ _ _ _ full, gather_append, selected _ _ _ _ hit, (contract w r f ok).1]

/-- A call copies both the previous closure and all argument leaves from the
same caller. Source cells may repeat or overlap any destination. -/
def moves (target : ScriptTail.Move) (fields : List (List ScriptTail.Move)) :=
  target :: fields.flatten

theorem inputs (owns : Nat → Bool) (blank : V) (caller : Cells V)
    (target : ScriptTail.Move) (fields : List (List ScriptTail.Move))
    (plan : List ScriptTail.Move) (perm : plan.Perm (moves target fields))
    (unique : ((moves target fields).map Prod.fst).Nodup)
    (privateCells : ∀ i ∈ (moves target fields).map Prod.fst, owns i = true) :
    let start := ScriptCall.invoke owns blank caller plan
    start target.1 = caller target.2 ∧
    (∀ arg ∈ fields, ∀ dest src, (dest,src) ∈ arg → start dest = caller src) ∧
    (∀ i, i ∉ (moves target fields).map Prod.fst → owns i = true → start i = blank) ∧
    (∀ i, owns i = false → start i = caller i) := by
  have keys := perm.map Prod.fst
  have h := ScriptCall.enter owns blank caller plan (keys.nodup_iff.mpr unique)
    (fun i m => privateCells i (keys.mem_iff.mp m))
  refine ⟨h.1 _ _ (perm.mem_iff.mpr (by simp [moves])), ?_, ?_, h.2.2⟩
  · intro arg mem dest src pair
    exact h.1 _ _ (perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨arg,mem,pair⟩)))
  · intro i missing
    exact h.2.1 i (fun m => missing (keys.mem_iff.mp m))

namespace Replay

/-- Register destinations observed before sorting, the actual invocation,
and the number of arguments at the first dispatch. -/
def check (widths : List Nat) (used first limit : Nat) (target : ScriptTail.Move)
    (fields : List (List ScriptTail.Move)) (plan : List ScriptTail.Move) : Bool :=
  let keys := (moves target fields).map Prod.fst
  !widths.isEmpty && used == width widths && first == target.1 &&
    decide (plan.Perm (moves target fields)) && decide keys.Nodup &&
    keys.all (fun i => first ≤ i && i < limit)

theorem check_iff (widths : List Nat) (used first limit : Nat) (target : ScriptTail.Move)
    (fields : List (List ScriptTail.Move)) (plan : List ScriptTail.Move) :
    check widths used first limit target fields plan = true ↔
      widths ≠ [] ∧ used = width widths ∧ first = target.1 ∧ plan.Perm (moves target fields) ∧
      ((moves target fields).map Prod.fst).Nodup ∧
      ∀ i ∈ (moves target fields).map Prod.fst, first ≤ i ∧ i < limit := by
  simp [check, List.all_eq_true, and_assoc]

theorem sound {widths : List Nat} {used first limit : Nat} {target : ScriptTail.Move}
    {fields : List (List ScriptTail.Move)} {plan : List ScriptTail.Move}
    (ok : check widths used first limit target fields plan = true) (blank : V) (caller : Cells V) :
    let start := ScriptCall.invoke (fun i => first ≤ i && i < limit) blank caller plan
    (∀ k, k ≤ used ↔ ∀ s ∈ widths, k ≤ max 1 s) ∧
    start first = caller target.2 ∧
    ∀ arg ∈ fields, ∀ dest src, (dest,src) ∈ arg → start dest = caller src := by
  rcases (check_iff ..).mp ok with ⟨arms, size, pos, perm, unique, localArgs⟩
  have spec := inputs (fun i => first ≤ i && i < limit) blank caller target fields plan
    perm unique (by simpa using localArgs)
  exact ⟨fun k => by rw [size, width_iff arms], by rw [← pos] at spec; exact spec.1, spec.2.1⟩

end Replay

end Yulang.ReturnedArguments
