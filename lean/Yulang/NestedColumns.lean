import Std

/-!
A list-valued field has one length per parent row followed by the
concatenated children. A window in a parent column selects a contiguous
window in each child. Reapply this step for every intervening list,
including levels whose selected rows have no children. A product
reuses the incoming window for each field independently.
-/
namespace Yulang.NestedColumns

variable {α : Type}

-- Indexing the column for a key selects exactly that field of the
-- original row. The key order can be chosen independently of the
-- order of evaluation of the fields. Out-of-range indices stay absent.
theorem field_at {Key : Type} (keys : List Key) (rows : List (Key → α)) (i j : Nat) :
    ((keys.map (fun k => rows.map (fun row => row k)))[j]?).bind (fun col => col[i]?) =
      rows[i]?.bind (fun row => keys[j]?.map row) := by
  simp only [List.getElem?_map]
  cases keys[j]? <;> cases hr : rows[i]? <;> simp [List.getElem?_map, hr]

/-- §4.3, §4b.1. The original and replacement records can have
different extra fields. Project each evaluated value onto the required
keys. Updating the stored columns then agrees with selecting those
columns after replacing a row in the common view. -/
theorem field_view_update {Key Row New : Type} (keys : List Key)
    (read : Row → Key → α) (supply : New → Key → α)
    (rows : List Row) (i : Nat) (v : New) :
    keys.map (fun k => (rows.map (fun r => read r k)).set i (supply v k)) =
      keys.map (fun k => ((rows.map read).set i (supply v)).map (fun row => row k)) := by
  simp [List.map_set, List.map_map, Function.comp_def]

/-- A storage layout for an inferred row can reserve a presence
column for every key of any producer. Assuming this coverage, every
key reads back the new row exactly, even a key absent at allocation.
The coverage check and the choice of representation are separate. -/
theorem sparse_field_update {Key : Type} [DecidableEq Key] (keys : List Key)
    (rows : List (Key → Option α)) (i : Nat) (new : Key → Option α)
    (covers : ∀ row ∈ new :: rows, ∀ k, row k ≠ none → k ∈ keys) (k : Key) :
    (if k ∈ keys then (rows.map (fun row => row k)).set i (new k)
     else List.replicate rows.length none) =
      (rows.set i new).map (fun row => row k) := by
  split
  · rw [List.map_set]
  · rename_i missing
    have absent : (rows.set i new).map (fun row => row k) =
        (rows.set i new).map (fun _ => none) := by
      apply List.map_congr_left
      intro row member
      have inRows : row ∈ new :: rows := by
        rcases List.mem_or_eq_of_mem_set member with h | rfl <;> simp [*]
      cases h : row k with
      | none => rfl
      | some a => exact (missing (covers row inRows k (by simp [h]))).elim
    rw [absent, List.map_const', List.length_set]

/-- For a finite set of producers, taking the union of their keys
covers any replacement chosen from that set. A covered key needs
a presence test exactly when some producer can omit it. -/
theorem inferred_field_update {Key : Type} [DecidableEq Key]
    (producers : List (List Key)) (rows : List (Key → Option α))
    (i : Nat) (new : Key → Option α)
    (sources : ∀ row ∈ new :: rows, ∃ keys ∈ producers, ∀ k, row k ≠ none ↔ k ∈ keys)
    (k : Key) :
    let fields := producers.flatten
    let missing := producers.any (fun keys => !keys.contains k)
    (k ∈ fields ↔ ∃ keys ∈ producers, k ∈ keys) ∧
    (missing = true ↔ ∃ keys ∈ producers, k ∉ keys) ∧
    (missing = false → ∀ row ∈ new :: rows, row k ≠ none) ∧
    (if k ∈ fields then (rows.map (fun row => row k)).set i (new k)
     else List.replicate rows.length none) =
      (rows.set i new).map (fun row => row k) := by
  refine ⟨List.mem_flatten, ?_, ?_, sparse_field_update _ _ _ _ ?_ _⟩
  · simp
  · intro present row hr
    obtain ⟨keys, hk, h⟩ := sources row hr
    simp at present
    exact (h k).mpr (present keys hk)
  · intro row hr key present
    obtain ⟨keys, hk, h⟩ := sources row hr
    exact List.mem_flatten.mpr ⟨keys, hk, (h key).mp present⟩

def window (start count : Nat) (xs : List α) : List α :=
  (xs.drop start).take count

def sizes (rows : List (List α)) : List Nat := rows.map List.length

-- A half-open interval can be advanced through lengths without
-- examining any scalar payload.
def descend (lengths : List Nat) (start count : Nat) : Nat × Nat :=
  ((lengths.take start).sum, (window start count lengths).sum)

theorem middle (xs ys zs : List α) :
    window xs.length ys.length (xs ++ ys ++ zs) = ys := by
  simp only [window, List.append_assoc, List.drop_left, List.take_left]

theorem width (rows : List (List α)) : (sizes rows).sum = rows.flatten.length := by
  induction rows with
  | nil => rfl
  | cons _ _ ih => simp [sizes] at ih ⊢

theorem boundaries (xs ys zs : List (List α)) :
    descend (sizes (xs ++ ys ++ zs)) xs.length ys.length =
      (xs.flatten.length, ys.flatten.length) := by
  rw [← width, ← width]
  have hx : (sizes xs).length = xs.length := List.length_map _
  have hy : (sizes ys).length = ys.length := List.length_map _
  have h : sizes (xs ++ ys ++ zs) = sizes xs ++ sizes ys ++ sizes zs := by
    simp [sizes]
  rw [h, ← hx, ← hy]
  simp only [descend, List.append_assoc, List.take_left, window, List.drop_left]

theorem segment (xs ys zs : List (List α)) :
    let span := descend (sizes (xs ++ ys ++ zs)) xs.length ys.length
    window span.1 span.2 (xs ++ ys ++ zs).flatten = ys.flatten := by
  dsimp only
  rw [boundaries, List.flatten_append, List.flatten_append]
  exact middle _ _ _

/-- Nominal octet sequences share the nested-list layout. Reconstruction
must use the constructor for the same abstraction that was packed. -/
theorem opaque_row {A : Type} (pack : A → List UInt8) (wrap : List UInt8 → A)
    (inverse : ∀ a, wrap (pack a) = a) (xs ys : List A) (a : A) :
    let rows := xs.map pack ++ [pack a] ++ ys.map pack
    let span := descend (sizes rows) xs.length 1
    wrap (window span.1 span.2 rows.flatten) = a := by
  have h := segment (xs.map pack) [pack a] (ys.map pack)
  simp only [List.length_map, List.length_singleton, List.flatten_singleton] at h
  dsimp only
  rw [h, inverse]

theorem nested (xs ys zs : List (List (List α))) :
    let all := xs ++ ys ++ zs
    let outer := descend (sizes all) xs.length ys.length
    let inner := descend (sizes all.flatten) outer.1 outer.2
    window inner.1 inner.2 all.flatten.flatten = ys.flatten.flatten := by
  dsimp only
  rw [boundaries, List.flatten_append, List.flatten_append]
  exact segment _ _ _

-- Replace the whole selected segment before publishing new lengths.
-- This need not preserve the size of the inner list.
def splice (start count : Nat) (new data : List α) : List α :=
  data.take start ++ new ++ data.drop (start + count)

theorem replace (xs ys zs : List (List α)) (new : List α) :
    let span := descend (sizes (xs ++ ys ++ zs)) xs.length ys.length
    splice span.1 span.2 new (xs ++ ys ++ zs).flatten = xs.flatten ++ new ++ zs.flatten := by
  dsimp only
  rw [boundaries, List.flatten_append, List.flatten_append]
  simp only [splice, ← List.length_append, List.drop_left]
  rw [List.append_assoc xs.flatten ys.flatten, List.take_left]

-- A fold appending rows needs both columns before the first iteration.
-- The empty state is a pair of empty columns even for a zero-trip loop.
def push (state : List Nat × List α) (row : List α) :=
  (state.1 ++ [row.length], state.2 ++ row)

theorem foldRows (rows : List (List α)) (lens : List Nat) (data : List α) :
    rows.foldl push (lens, data) = (lens ++ sizes rows, data ++ rows.flatten) := by
  induction rows generalizing lens data with
  | nil => simp [sizes]
  | cons row rows ih =>
    rw [List.foldl_cons, push, ih]
    simp [sizes]

theorem emptySeed (rows : List (List α)) :
    rows.foldl push ([], []) = (sizes rows, rows.flatten) := by
  simp [foldRows]

-- §3c.1 and §4: opt is a nominal type. Its column has the storage
-- of a ragged column whose rows have length zero or one. Only just
-- contributes a payload. In particular nil takes no value from the
-- next row, and just [] still contributes one (empty) list.
def optionalRows (xs : List (Option α)) : List (List α) :=
  xs.map Option.toList

/-- §3.1, §4.3. With no fields, one private zero per row suffices
for checked indexing. The very same column describes an optional
field missing in every row, with no payloads to read. -/
theorem empty_record_markers (rows : List (Empty → α)) (i : Nat) :
    let markers := rows.map (fun _ => (0 : Nat))
    let missing := optionalRows (rows.map (fun _ => (none : Option α)))
    markers[i]?.map (fun _ e => Empty.elim e) = rows[i]? ∧
      sizes missing = markers ∧ missing.flatten = [] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.getElem?_map]
    cases rows[i]? with
    | none => rfl
    | some row =>
      apply congrArg some
      funext e
      exact Empty.elim e
  · simp [optionalRows, sizes, Function.comp_def]
  · simp [optionalRows]

theorem optional_fold (xs : List (Option α)) :
    (optionalRows xs).foldl push ([], []) =
      (xs.map (fun x => if x.isSome then 1 else 0), xs.filterMap id) := by
  rw [emptySeed]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [optionalRows, sizes] at ih ⊢ <;> exact ih

theorem optional_read (xs ys : List (Option α)) (x : Option α) :
    let rows := optionalRows xs ++ [x.toList] ++ optionalRows ys
    let span := descend (sizes rows) xs.length 1
    (window span.1 span.2 rows.flatten).head? = x := by
  have h : (optionalRows xs).length = xs.length := List.length_map _
  have e := segment (optionalRows xs) [x.toList] (optionalRows ys)
  simp only [h, List.length_cons, List.length_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil] at e
  dsimp only
  rw [e]
  cases x <;> rfl

theorem optional_replace (xs ys : List (Option α)) (x y : Option α) :
    let rows := optionalRows xs ++ [x.toList] ++ optionalRows ys
    let span := descend (sizes rows) xs.length 1
    splice span.1 span.2 y.toList rows.flatten =
      (optionalRows (xs ++ [y] ++ ys)).flatten := by
  have h : (optionalRows xs).length = xs.length := List.length_map _
  have e := replace (optionalRows xs) [x.toList] (optionalRows ys) y.toList
  simp only [h, List.length_cons, List.length_nil] at e
  dsimp only
  rw [e]
  simp [optionalRows]

/-- §4.3, §4.5. A replacement may have a wider payload than the
declared option. Apply the same projection to its zero-or-one payloads
as at construction. The selected tag and all other rows survive. -/
theorem optional_view_replace {β : Type} (view : β → α)
    (xs ys : List (Option α)) (old : Option α) (new : Option β) :
    let rows := optionalRows xs ++ [old.toList] ++ optionalRows ys
    let span := descend (sizes rows) xs.length 1
    splice span.1 span.2 (new.toList.map view) rows.flatten =
      (optionalRows (xs ++ [new.map view] ++ ys)).flatten ∧
    (new.map view).toList.length = new.toList.length := by
  have compatible : (new.map view).toList = new.toList.map view := by
    cases new <;> rfl
  dsimp only
  rw [← compatible]
  exact ⟨optional_replace xs ys old (new.map view), by rw [compatible, List.length_map]⟩

-- §4.3, §3b.3. An optional record field uses the same zero-or-one
-- storage internally. The key stays part of the record layout.
-- Inserting or deleting it changes both the presence column and the
-- child window. A read uses the NEW lengths and returns absence or the
-- new field, even when its payload is itself an empty list.
theorem optional_field_update (xs ys : List (Option α)) (old new : Option α) :
    let rows := optionalRows xs ++ [old.toList] ++ optionalRows ys
    let first := descend (sizes rows) xs.length 1
    let payloads := splice first.1 first.2 new.toList rows.flatten
    let lengths := splice xs.length 1 [new.toList.length] (sizes rows)
    let next := descend lengths xs.length 1
    (window next.1 next.2 payloads).head? = new := by
  have mask (a b : List Nat) (m n : Nat) :
      splice a.length 1 [n] (a ++ [m] ++ b) = a ++ [n] ++ b := by
    have endpos : a.length + 1 = (a ++ [m]).length := by simp
    unfold splice
    rw [endpos, List.drop_left, List.append_assoc a [m], List.take_left]
  have change :
      splice xs.length 1 [new.toList.length]
          (sizes (optionalRows xs ++ [old.toList] ++ optionalRows ys)) =
        sizes (optionalRows xs ++ [new.toList] ++ optionalRows ys) := by
    simpa [sizes, optionalRows] using mask (sizes (optionalRows xs)) (sizes (optionalRows ys))
      old.toList.length new.toList.length
  have payload := optional_replace xs ys old new
  dsimp only at payload ⊢
  rw [change, payload]
  simpa [optionalRows] using optional_read xs ys new

-- §3b.3, §4.1. A projected field of type any can use an opaque
-- packet, with its presence bit outside that packet. On absence the
-- payload slot may still contain an arbitrary earlier value. Replacing
-- one row preserves every other observation, including out of bounds.
theorem optional_packet_update {β : Type} (pack : α → β) (read : β → Option α)
    (roundtrip : ∀ a, read (pack a) = some a)
    (rows : List (Option α)) (stale previous : β) (new : Option α) (i j : Nat) :
    let write (pad : β) (x : Option α) := (x.isSome, (x.map pack).getD pad)
    let decode (x : Bool × β) := if x.1 then read x.2 else none
    (((rows.map (write previous)).set i (write stale new))[j]?).map decode =
      (rows.set i new)[j]? := by
  intro write decode
  have left (pad : β) (x : Option α) : decode (write pad x) = x := by
    cases x <;> simp [write, decode, roundtrip]
  rw [← List.getElem?_map, List.map_set, List.map_map, left]
  have same : decode ∘ write previous = id := funext (left previous)
  rw [same, List.map_id]

-- Repeated writes can consult earlier reads to select both the index
-- and the next value. An absent constructor leaves an arbitrary stale
-- packet behind. Neither the next step nor the final view can see it.
theorem optional_packet_steps {β Input : Type} (pack : α → β) (read : β → Option α)
    (roundtrip : ∀ a, read (pack a) = some a)
    (step : List (Option α) → Input → Nat × Option α) (stale : Input → β)
    (inputs : List Input) (seed : List (Bool × β)) :
    let decode (x : Bool × β) := if x.1 then read x.2 else none
    let lower (storage : List (Bool × β)) (x : Input) :=
      let w := step (storage.map decode) x
      storage.set w.1 (w.2.isSome, (w.2.map pack).getD (stale x))
    let update (rows : List (Option α)) (x : Input) :=
      let w := step rows x
      rows.set w.1 w.2
    (inputs.foldl lower seed).map decode = inputs.foldl update (seed.map decode) := by
  intro decode lower update
  have next (storage : List (Bool × β)) (x : Input) :
      (lower storage x).map decode = update (storage.map decode) x := by
    simp only [lower, update, List.map_set]
    cases (step (storage.map decode) x).2 <;> simp [decode, roundtrip]
  induction inputs generalizing seed with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, ih, next]

-- A stored just can capture the packet read on the previous iteration.
-- Descending leaves pending constructors in reverse order. Returning
-- through them agrees with rebuilding the unary value from its child.
-- A leaf may itself be an independently traversed list or product.
theorem unary_frames {Label : Type} (wrap : Label → α → α)
    (child : α) (path pending : List Label) :
    (path.reverse ++ pending).foldl (fun v l => wrap l v) child =
      pending.foldl (fun v l => wrap l v) (path.foldr wrap child) := by
  rw [List.foldl_append, List.foldl_reverse]

-- §7.6. The grouping decision belongs to the returned child. Text
-- inside quotes, tuples and lists need not be inspected by its parent.
def showUnary (name : String) (child : String × Bool) : String × Bool :=
  if child.2 then (name ++ "(" ++ child.1 ++ ")", false)
  else (name ++ " " ++ child.1, true)

theorem unary_spaces (names : List String) (shown : String) (space : Bool) :
    (names.reverse.foldl (fun v n => showUnary n v) (shown, space)).2 =
      names.foldr (fun _ b => !b) space := by
  rw [List.foldl_reverse]
  induction names with
  | nil => rfl
  | cons n tail ih =>
    simp only [List.foldr_cons]
    change (showUnary n (tail.foldr showUnary (shown, space))).2 = _
    have step (s : String × Bool) : (showUnary n s).2 = !s.2 := by
      rcases s with ⟨_, b⟩
      cases b <;> rfl
    rw [step, ih]

-- A structural item may first determine the representation of the
-- accumulator in the callback. Specializing the first call consumes
-- exactly one item, including for a monadic step with visible effects.
theorem specializeFirst {M : Type → Type} [Monad M] {β : Type}
    (xs : List α) (init : β) (step : β → α → M β) :
    (match xs with
      | [] => pure init
      | x :: rest => do
        let first ← step init x
        rest.foldlM step first) = xs.foldlM step init := by
  cases xs <;> rfl

end Yulang.NestedColumns
