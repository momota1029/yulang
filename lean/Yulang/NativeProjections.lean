import Yulang.NativeFrames

/-!
# Replaying a path of checked projections

A handle denotes a value within one immutable root, and a site belongs to
one checked template. For that pair, decoding determines the selected
branch, writes and logical charge. These are assumptions about decoding,
not a proof of Rust handle identity, memory safety or generated code.

The log never contains the old register frame, budget, callback or
handler state. Even a hit runs the continuation of the current read.
-/
namespace Yulang.RecursiveFrames.Native.Projections

abbrev Key := Nat × Nat
abbrev Frame (V : Type) := Nat → V

structure Row (V : Type) where
  next : Nat
  writes : List (Nat × V)
  charge : Nat

abbrev Log (V : Type) := List (Key × Row V)

inductive Cursor (V : Type) where
  | record (rev : Log V)
  | play (rest : Log V)

variable {V A T F S E : Type} {labels : Nat} (decode : Key → Option (Row V))

def Valid : Cursor V → Prop
  | .record xs | .play xs => ∀ p ∈ xs, decode p.1 = some p.2

/-- A new root or template may always start from an empty log. -/
theorem reset : Valid decode (.record []) := by simp [Valid]

theorem rewind (xs : Log V) (ok : Valid decode (.record xs)) :
    Valid decode (.play xs.reverse) := by simpa [Valid] using ok

/-- Replace just the first packet after rebuilding a root. Keys are
(handle, site). No suffix read may inspect the root or its payload tuple.
Decoding of the other visited handles must agree, including the numbers
of handles in their writes. Establishing this sharing is a premise.
The new head may change the subsequent path, so dispatch_exact still
checks each key and may restart from the new input. -/
theorem refresh {fresh : Key → Option (Row V)} {root payload site : Nat}
    {old new : Row V} {tail : Log V}
    (ok : Valid decode (.play (((root, site), old) :: tail)))
    (head : fresh (root, site) = some new)
    (skip : ∀ p ∈ tail, p.1.1 ≠ root ∧ p.1.1 ≠ payload)
    (shared : ∀ p ∈ tail, p.1.1 ≠ root → p.1.1 ≠ payload → fresh p.1 = decode p.1) :
    Valid fresh (.play (((root, site), new) :: tail)) := by
  intro p member
  rcases List.mem_cons.mp member with rfl | inside
  · exact head
  · obtain ⟨child, field⟩ := skip p inside
    exact (shared p inside child field).trans (ok p (List.mem_cons_of_mem _ inside))

def read (k : Key) : Cursor V → Option (Row V × Cursor V)
  | .record xs => (decode k).map fun r => (r, .record ((k, r) :: xs))
  | .play [] => none
  | .play ((key, r) :: tail) => if key = k then some (r, .play tail) else none

theorem read_exact {k : Key} {c d : Cursor V} {r : Row V}
    (ok : Valid decode c) (got : read decode k c = some (r, d)) :
    decode k = some r ∧ Valid decode d := by
  cases c with
  | record xs =>
    cases h : decode k with
    | none => simp [read, h] at got
    | some v =>
      simp [read, h] at got
      obtain ⟨rfl, rfl⟩ := got
      exact ⟨rfl, by simpa [Valid, h] using ok⟩
  | play xs =>
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨j, v⟩ := p
      by_cases same : j = k
      · subst j
        simp [read] at got
        obtain ⟨rfl, rfl⟩ := got
        simpa [Valid] using ok
      · simp [read, same] at got

/-- Later reads can depend on newly computed values. The continuation
receives the branch, remaining budget and updated current registers. -/
inductive Block (V A : Type) where
  | finish (answer : Option A)
  | project (key : Key) (budget : Nat) (frame : Frame V)
      (go : Nat → Nat → Frame V → Block V A)

def install (r : Row V) (frame : Frame V) : Frame V :=
  r.writes.foldl (fun f (dst, v) i => if i = dst then v else f i) frame

def direct : Block V A → Option A
  | .finish a => a
  | .project k n f go =>
    match decode k with
    | none => none
    | some r =>
      if r.charge ≤ n then direct (go r.next (n - r.charge) (install r f)) else none

def replay : Block V A → Cursor V → Option (A × Cursor V)
  | .finish a, c => a.map fun y => (y, c)
  | .project k n f go, c =>
    match read decode k c with
    | none => none
    | some (r, d) =>
      if r.charge ≤ n then replay (go r.next (n - r.charge) (install r f)) d else none

theorem block_exact (b : Block V A) {c d : Cursor V} {y : A}
    (ok : Valid decode c) (got : replay decode b c = some (y, d)) :
    direct decode b = some y ∧ Valid decode d := by
  induction b generalizing c with
  | finish a =>
    cases a with
    | none => contradiction
    | some x =>
      simp [replay] at got
      obtain ⟨rfl, rfl⟩ := got
      exact ⟨rfl, ok⟩
  | project k n f go ih =>
    rw [replay] at got
    cases h : read decode k c with
    | none => simp [h] at got
    | some p =>
      obtain ⟨r, t⟩ := p
      obtain ⟨fresh, valid⟩ := read_exact decode ok h
      by_cases room : r.charge ≤ n
      · simp only [h, ite_eq_left room] at got
        rw [direct, fresh]
        simp only [ite_eq_left room]
        exact ih _ _ _ valid got
      · simp [h, room] at got

abbrev Blocks (T F S V : Type) := Site T F → S → Block V (Action T F S)

def plain (b : Blocks T F S V) : Code T F S := fun q x => direct decode (b q x)

def carry (c : Cursor V) : Action T F S → Action T F (S × Cursor V)
  | .done y => .done (y, c)
  | .stop y => .stop (y, c)
  | .tail t a => .tail t (a, c)
  | .call t a f => .call t (a, c) f

def cached (b : Blocks T F S V) : Code T F (S × Cursor V) := fun q (x, c) =>
  (replay decode (b q x) c).map fun (action, d) => carry d action

/-- Every successful recording or replay preserves the answer, including
any handler state in S. A cut can leave unread packets in the log. -/
theorem execute_exact (b : Blocks T (Saved labels E) S V) (capacity fuel : Nat)
    (q : Site T (Saved labels E)) (s : S) (sp : Nat) (slots : Slots (Saved labels E))
    {c d : Cursor V} {y : S} (ok : Valid decode c)
    (got : execute (cached decode b) capacity fuel q (s, c) sp slots = some (y, d)) :
    execute (plain decode b) capacity fuel q s sp slots = some y ∧ Valid decode d := by
  induction fuel generalizing q s sp slots c with
  | zero => contradiction
  | succ n ih =>
    rw [execute] at got
    unfold cached at got
    cases h : replay decode (b q s) c with
    | none => simp [h] at got
    | some p =>
      obtain ⟨a, t⟩ := p
      obtain ⟨fresh, valid⟩ := block_exact decode _ ok h
      rw [execute]
      unfold plain
      cases a with
      | stop z =>
        simp [h, carry] at got
        obtain ⟨rfl, rfl⟩ := got
        exact ⟨by simp [fresh], valid⟩
      | tail u x =>
        simp only [h, Option.map_some, carry] at got
        simp only [fresh]
        exact ih (.enter u) x sp slots valid got
      | call u x saved =>
        by_cases room : sp < capacity
        · simp only [h, Option.map_some, carry, ite_eq_left room] at got
          simp only [fresh, ite_eq_left room]
          exact ih (.enter u) x (sp + 1) (write slots sp saved) valid got
        · simp [h, carry, room] at got
      | done z =>
        cases sp with
        | zero =>
          simp [h, carry] at got
          obtain ⟨rfl, rfl⟩ := got
          exact ⟨by simp [fresh], valid⟩
        | succ i =>
          cases top : slots i with
          | none => simp [h, carry, top] at got
          | some saved =>
            simp only [h, Option.map_some, carry, top] at got
            simp only [fresh, top]
            exact ih (.resume saved) z i slots valid got

/-- Divergence, a failed guard or an exhausted log can only reject
the private attempt. The fallback restarts from the original state. -/
theorem dispatch_exact (b : Blocks T (Saved labels E) S V) (capacity fuel : Nat)
    (t : T) (s : S) (c : Cursor V) (ok : Valid decode c) :
    let original := execute (plain decode b) capacity fuel (.enter t) s 0 (fun _ => none)
    (match execute (cached decode b) capacity fuel (.enter t) (s, c) 0 (fun _ => none) with
     | some (y, _) => some y
     | none => original) = original := by
  dsimp only
  cases h : execute (cached decode b) capacity fuel (.enter t) (s, c) 0 (fun _ => none) with
  | none => rfl
  | some p =>
    obtain ⟨y, d⟩ := p
    exact (execute_exact decode b capacity fuel _ _ _ _ ok h).1.symm

/-- Recording prepends to the reverse log. Playing consumes exactly
the same chronological prefix, even in the presence of a later suffix. -/
def Path (exec : Cursor V → Option (A × Cursor V)) (y : A) : Prop :=
  ∃ xs : Log V,
    (∀ rev, exec (.record rev) = some (y, .record (xs.reverse ++ rev))) ∧
    (∀ tail, exec (.play (xs ++ tail)) = some (y, .play tail))

private theorem purePath (y : A) : Path (V := V) (fun c => some (y, c)) y :=
  ⟨[], fun _ => rfl, fun _ => rfl⟩

private theorem append {B : Type} {a : A} {b : B}
    {f : Cursor V → Option (A × Cursor V)} {g h : Cursor V → Option (B × Cursor V)}
    (left : Path f a) (right : Path g b)
    (step : ∀ c d, f c = some (a, d) → h c = g d) : Path h b := by
  obtain ⟨xs, rec₁, play₁⟩ := left
  obtain ⟨ys, rec₂, play₂⟩ := right
  refine ⟨xs ++ ys, fun rev => ?_, fun tail => ?_⟩
  · rw [step _ _ (rec₁ rev), rec₂, List.reverse_append, List.append_assoc]
  · rw [List.append_assoc, step _ _ (play₁ (ys ++ tail)), play₂]

private theorem block_path (b : Block V A) {y : A} (ok : direct decode b = some y) :
    Path (replay decode b) y := by
  induction b with
  | finish a =>
    simp [direct] at ok
    subst a
    exact purePath y
  | project k n f go ih =>
    rw [direct] at ok
    cases h : decode k with
    | none => simp [h] at ok
    | some r =>
      by_cases fits : r.charge ≤ n
      · simp only [h, ite_eq_left fits] at ok
        have head : Path (read decode k) r :=
          ⟨[(k, r)], by simp [read, h], by simp [read]⟩
        apply append head (ih _ _ _ ok)
        intro c d got
        simp only [replay, got, ite_eq_left fits]
      · simp [h, fits] at ok

/-- If the ordinary machine succeeds, there is one sequence it records
and can replay for the very same inputs, without a retry. This models
unbounded log storage. The soundness theorem also permits a short log. -/
theorem same_path (b : Blocks T (Saved labels E) S V) (capacity fuel : Nat)
    (q : Site T (Saved labels E)) (s : S) (sp : Nat) (slots : Slots (Saved labels E))
    {y : S} (ok : execute (plain decode b) capacity fuel q s sp slots = some y) :
    Path (fun c => execute (cached decode b) capacity fuel q (s, c) sp slots) y := by
  induction fuel generalizing q s sp slots with
  | zero => contradiction
  | succ n ih =>
    rw [execute] at ok
    unfold plain at ok
    cases fresh : direct decode (b q s) with
    | none => simp [fresh] at ok
    | some a =>
      have head := block_path decode _ fresh
      cases a with
      | stop z =>
        simp [fresh] at ok
        subst z
        apply append head (purePath y)
        intro c d got
        rw [execute]
        simp [cached, got, carry]
      | tail u x =>
        simp only [fresh] at ok
        apply append head (ih (.enter u) x sp slots ok)
        intro c d got
        rw [execute]
        simp [cached, got, carry]
      | call u x saved =>
        by_cases room : sp < capacity
        · simp only [fresh, ite_eq_left room] at ok
          apply append head (ih (.enter u) x (sp + 1) (write slots sp saved) ok)
          intro c d got
          rw [execute]
          simp [cached, got, carry, room]
        · simp [fresh, room] at ok
      | done z =>
        cases sp with
        | zero =>
          simp [fresh] at ok
          subst z
          apply append head (purePath y)
          intro c d got
          rw [execute]
          simp [cached, got, carry]
        | succ i =>
          cases top : slots i with
          | none => simp [fresh, top] at ok
          | some saved =>
            simp only [fresh, top] at ok
            apply append head (ih (.resume saved) z i slots ok)
            intro c d got
            rw [execute]
            simp [cached, got, carry, top]

end Yulang.RecursiveFrames.Native.Projections
