import Std

/-! §3c.2 and §5.2. A checked iteration has an immutable input and may
publish a successor only on normal completion. A guard failure keeps the
first uncommitted item and the corresponding program state together.
The reference step may also cut the traversal and carry arbitrary effects. -/
namespace Yulang.RegisterLoops

-- Signed division in the register machine truncates towards zero.
-- The reference handles zero and the single overflowing quotient.
def checked (a b : Int64) : Option (Int64 × Int64) :=
  if b = 0 ∨ (a = Int64.minValue ∧ b = -1) then none
  else some (a / b, a % b)

theorem division (a b q r : Int64) (ok : checked a b = some (q, r)) :
    b ≠ 0 ∧ q.toInt = a.toInt.tdiv b.toInt ∧ r.toInt = a.toInt.tmod b.toInt := by
  unfold checked at ok
  split at ok
  · contradiction
  · next guard =>
    have nz : b ≠ 0 := fun h => guard (.inl h)
    cases ok
    refine ⟨nz, ?_, Int64.toInt_mod ..⟩
    by_cases h : a = Int64.minValue
    · exact Int64.toInt_div_of_ne_right _ _ (fun h' => guard (.inr ⟨h, h'⟩))
    · exact Int64.toInt_div_of_ne_left _ _ h

theorem miss (a b : Int64) :
    checked a b = none ↔ b = 0 ∨ (a = Int64.minValue ∧ b = -1) := by
  unfold checked
  split <;> simp_all

-- A stored suffix is observed through its own origin. A different
-- holder (including a packet) continues to refer to the input list.
theorem suffix {α : Type} (xs : List α) (skip i : Nat) (x : α) :
    (xs.drop skip).set i x = (xs.set (skip + i) x).drop skip :=
  List.set_drop

theorem indexed {α : Type} (xs : List α) (x : α) (i j : Nat) (inRange : i < xs.length) :
    (xs.set i x)[j]? = if i = j then some x else xs[j]? := by
  split
  · next h => subst j; exact List.getElem?_set_self inRange
  · next h => exact List.getElem?_set_ne h

-- At cursor i the direct field window is precisely the result of
-- unpacking the same row of a rectangular list of literal tuples.
theorem literal_fields {α : Type} (rows : List (List α)) (width i : Nat) (row : List α)
    (rect : ∀ r ∈ rows, r.length = width) (atRow : rows[i]? = some row) :
    (rows.flatten.drop (i * width)).take width = row := by
  induction rows generalizing i with
  | nil => simp at atRow
  | cons r rs ih =>
    have len := rect r (by simp)
    rw [List.flatten_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atRow
      rw [Nat.zero_mul, List.drop_zero, ← len, List.take_left, atRow]
    | succ i =>
      have rest : ∀ t ∈ rs, t.length = width := fun t h => rect t (by simp [h])
      rw [Nat.succ_mul, Nat.add_comm, ← len, ← List.drop_drop, List.drop_left, len]
      exact ih i rest (by simpa using atRow)

section
variable {State Item Answer : Type}

-- A cut can include an error, an operation and its continuation, or a
-- local exit. A published iteration cannot produce any of them.
def run (step : State → Item → Except Answer State) (s : State) :
    List Item → Except Answer State
  | [] => .ok s
  | x :: xs => match step s x with
    | .error e => .error e
    | .ok t => run step t xs

def advance (tryStep : State → Item → Option State) :
    Nat → State → List Item → State × List Item
  | 0, s, xs => (s, xs)
  | _ + 1, s, [] => (s, [])
  | fuel + 1, s, x :: xs => match tryStep s x with
    | none => (s, x :: xs)
    | some t => advance tryStep fuel t xs

theorem resume (step : State → Item → Except Answer State)
    (tryStep : State → Item → Option State)
    (sound : ∀ s x t, tryStep s x = some t → step s x = .ok t)
    (fuel : Nat) (s : State) (items : List Item) :
    let saved := advance tryStep fuel s items
    run step saved.1 saved.2 = run step s items := by
  induction fuel generalizing s items with
  | zero => rfl
  | succ n ih =>
    cases items with
    | nil => rfl
    | cons x xs =>
      simp only [advance]
      cases h : tryStep s x with
      | none => rfl
      | some t => simpa only [run, sound s x t h] using ih t xs

-- An SSA loop carries its fields in private words. Only a complete
-- fold can replace the incoming state. No intermediate state is
-- visible to the ordinary machine, even if a late guard fails.
variable {Words : Type}

def speculate (step : State → Item → Except Answer State)
    (attempt : Words → Item → Option Words) (expand : Words → State)
    (initial : Words) (items : List Item) : Except Answer State :=
  match items.foldlM attempt initial with
  | some final => .ok (expand final)
  | none => run step (expand initial) items

theorem rollback (step : State → Item → Except Answer State)
    (attempt : Words → Item → Option Words) (expand : Words → State)
    (initial current : Words) (front rest : List Item) (x : Item)
    (reached : front.foldlM attempt initial = some current)
    (declined : attempt current x = none) :
    speculate step attempt expand initial (front ++ x :: rest) =
      run step (expand initial) (front ++ x :: rest) := by
  unfold speculate
  rw [List.foldlM_append, reached]
  simp [List.foldlM_cons, declined]

theorem speculate_exact (step : State → Item → Except Answer State)
    (attempt : Words → Item → Option Words) (expand : Words → State)
    (sound : ∀ s x t, attempt s x = some t → step (expand s) x = .ok (expand t))
    (initial : Words) (items : List Item) :
    speculate step attempt expand initial items = run step (expand initial) items := by
  unfold speculate
  split
  · rename_i final done
    induction items generalizing initial with
    | nil =>
      change some initial = some final at done
      cases done
      rfl
    | cons x xs ih =>
      rw [List.foldlM_cons] at done
      cases h : attempt initial x with
      | none => simp [h] at done
      | some next =>
        simp only [h, Option.bind_eq_bind, Option.bind_some] at done
        simpa only [run, sound initial x next h] using ih next done
  · rfl

-- An affine arm can resume once or finish its owner without resuming.
-- Reuse run for private iterations. An early answer is final, whereas
-- a failed guard has no answer and discards the entire private prefix.
namespace Affine

variable (step : State → Item → Except Answer State)
  (attempt : Words → Item → Except (Option Answer) Words) (expand : Words → State)

def speculate (initial : Words) (items : List Item) : Except Answer State :=
  match run attempt initial items with
  | .ok final => .ok (expand final)
  | .error (some answer) => .error answer
  | .error none => run step (expand initial) items

private theorem after_prefix {initial current : Words} {front : List Item}
    (reached : run attempt initial front = .ok current) (rest : List Item) :
    run attempt initial (front ++ rest) = run attempt current rest := by
  induction front generalizing initial with
  | nil =>
    cases reached
    rfl
  | cons x xs ih =>
    cases h : attempt initial x with
    | error e => simp [run, h] at reached
    | ok t =>
      simp only [List.cons_append, run, h] at reached ⊢
      exact ih reached

-- There is no condition on the suffix or on the private value after
-- the cut. All observations on this path are carried by the answer.
theorem cut (initial current : Words) (front rest : List Item) (x : Item) (answer : Answer)
    (reached : run attempt initial front = .ok current)
    (stopped : attempt current x = .error (some answer)) :
    speculate step attempt expand initial (front ++ x :: rest) = .error answer := by
  rw [speculate, after_prefix attempt reached, run, stopped]

theorem rollback (initial current : Words) (front rest : List Item) (x : Item)
    (reached : run attempt initial front = .ok current)
    (declined : attempt current x = .error none) :
    speculate step attempt expand initial (front ++ x :: rest) =
      run step (expand initial) (front ++ x :: rest) := by
  rw [speculate, after_prefix attempt reached, run, declined]

theorem speculate_exact
    (resume : ∀ s x t, attempt s x = .ok t → step (expand s) x = .ok (expand t))
    (stop : ∀ s x a, attempt s x = .error (some a) → step (expand s) x = .error a)
    (initial : Words) (items : List Item) :
    speculate step attempt expand initial items = run step (expand initial) items := by
  unfold speculate
  induction items generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    simp only [run]
    cases h : attempt initial x with
    | ok t =>
      simp only [resume initial x t h]
      exact ih t
    | error e =>
      cases e with
      | none => rfl
      | some a => simp only [stop initial x a h]

end Affine

-- A native entry receives a fresh input vector, private state and range
-- on every call. Its result distinguishes completion, a handler answer
-- and a failed guard, just as in Affine.speculate.
namespace Native

variable {Plan Input : Type}

abbrev Code (Input Words Item Answer : Type) :=
  List Input → Words → List Item → Except (Option Answer) Words

variable (attempt : Plan → List Input → Words → Item → Except (Option Answer) Words)
  (valid : Plan → List Input → Words → List Item → Prop)

def Sound (key : Plan × Nat) (code : Code Input Words Item Answer) : Prop :=
  ∀ (inputs : List Input) initial items, inputs.length = key.2 →
    valid key.1 inputs initial items →
    code inputs initial items = run (attempt key.1 inputs) initial items

variable [DecidableEq Plan]
  (cache : List ((Plan × Nat) × Code Input Words Item Answer)) (key : Plan × Nat)

def choose (fresh : Option (Code Input Words Item Answer)) :=
  match cache.find? (fun row => decide (row.1 = key)) with
  | some row => some row.2
  | none => fresh

-- Promote the hit or insert the freshly built entry. No update is
-- needed when neither lookup nor compilation yields a function.
theorem reuse (capacity : Nat)
    (ok : ∀ row ∈ cache, Sound attempt valid row.1 row.2)
    (fresh : Option (Code Input Words Item Answer))
    (built : ∀ f, fresh = some f → Sound attempt valid key f)
    (code : Code Input Words Item Answer) (selected : choose cache key fresh = some code) :
    let next := ((key, code) :: cache.filter (fun row => decide (row.1 ≠ key))).take capacity
    Sound attempt valid key code ∧ next.length ≤ capacity ∧
      ∀ row ∈ next, Sound attempt valid row.1 row.2 := by
  have sound : Sound attempt valid key code := by
    unfold choose at selected
    split at selected
    · rename_i row hit
      have same : row.1 = key := by simpa only [decide_eq_true_eq] using List.find?_some hit
      rw [← same, ← Option.some.inj selected]
      exact ok row (List.mem_of_find?_eq_some hit)
    · exact built code selected
  refine ⟨sound, ?_, ?_⟩
  · rw [List.length_take]
    exact Nat.min_le_left ..
  intro row member
  rcases List.mem_cons.mp (List.mem_of_mem_take member) with rfl | rest
  · exact sound
  · exact ok row (List.mem_filter.mp rest).1

-- History can affect only the offer to compile a short loop. A cache
-- hit can run at any count. A declined guard restarts the original
-- traversal, whereas a stopping arm returns its answer immediately.
theorem tier (work : Plan → Nat) (offer : Nat → Option (Code Input Words Item Answer))
    (ok : ∀ row ∈ cache, Sound attempt valid row.1 row.2)
    (built : ∀ n f, offer n = some f → Sound attempt valid key f)
    (step : State → Item → Except Answer State) (expand : Words → State)
    (inputs : List Input) (initial : Words) (items : List Item)
    (arity : inputs.length = key.2) (allowed : valid key.1 inputs initial items)
    (resume : ∀ s x t, attempt key.1 inputs s x = .ok t → step (expand s) x = .ok (expand t))
    (stop : ∀ s x a, attempt key.1 inputs s x = .error (some a) → step (expand s) x = .error a) :
    let result := match choose cache key (offer (work key.1)) with
      | some code => code inputs initial items
      | none => run (attempt key.1 inputs) initial items
    (match result with
      | .ok final => .ok (expand final)
      | .error (some answer) => .error answer
      | .error none => run step (expand initial) items) = run step (expand initial) items := by
  have exactRun := Affine.speculate_exact step (attempt key.1 inputs) expand resume stop initial items
  cases selected : choose cache key (offer (work key.1)) with
  | none => exact exactRun
  | some code =>
    have sound := (reuse attempt valid cache key cache.length ok _ (built _) code selected).1
    simp only [sound inputs initial items arity allowed]
    exact exactRun

-- Cell indexes only the distinct state roots of one plan. The site,
-- handler choice, permissions and kinds are checked separately. Each
-- reference must resolve again in the current frame, including aliases.
theorem rebind {Ref Cell α : Type} [DecidableEq Cell]
    (slot : Ref → Cell) (offset : Cell → Nat) (direct : List Nat)
    (distinct : Function.Injective offset)
    (apart : ∀ c i, i ∈ direct → offset c ≠ i)
    (base : Nat) (pos : Ref → Nat)
    (checked : ∀ r, base ≤ pos r ∧ pos r - base = offset (slot r)) :
    (∀ r s, pos r = pos s ↔ slot r = slot s) ∧
    ∀ (regs : List α) (w : Ref) (x : α), pos w < regs.length →
      let next := regs.set (base + offset (slot w)) x
      (∀ r, next[pos r]? = if slot w = slot r then some x else regs[pos r]?) ∧
      ∀ i ∈ direct, next[base + i]? = regs[base + i]? := by
  have addr (r : Ref) : pos r = base + offset (slot r) := by
    rw [← (checked r).2, Nat.add_sub_of_le (checked r).1]
  have same (r s : Ref) : pos r = pos s ↔ slot r = slot s := by
    rw [addr r, addr s, Nat.add_left_cancel_iff, distinct.eq_iff]
  refine ⟨same, ?_⟩
  intro regs w x within
  dsimp only
  constructor
  · intro r
    rw [← addr w, indexed regs _ _ _ within]
    simp only [same]
  · intro i localRead
    exact List.getElem?_set_ne (fun h => apart (slot w) i localRead (Nat.add_left_cancel h))

end Native

-- Each invocation supplies the current input column and closure. An
-- unsuccessful guard need not predict the reference result. A successful
-- callback must represent the next state or the very same terminal answer.
namespace Callback

variable (expand : Words → State)

def Agrees (fast : Except (Option Answer) Words) (original : Except Answer State) : Prop :=
  match fast with
  | .ok next => original = .ok (expand next)
  | .error (some a) => original = .error a
  | .error none => True

-- The offset is relative to the visible slice. A miss declines the whole
-- attempt, leaving the meaning of an invalid index to the original code.
def read {α : Type} (data : Array α) (start width : Nat) (index : Int)
    (next : α → Except (Option Answer) Words) : Except (Option Answer) Words :=
  if 0 ≤ index ∧ index.toNat < width then
    match data[start + index.toNat]? with
    | some v => next v
    | none => .error none
  else .error none

-- The continuation may itself perform more checked reads. Its evidence
-- is needed only for the element reached through this invocation's view.
theorem column {α : Type} (data : Array α) (start width : Nat) (index : Int)
    (next : α → Except (Option Answer) Words) (original : Except Answer State)
    (ok : ∀ v, 0 ≤ index → ((data.toList.drop start).take width)[index.toNat]? = some v →
      Agrees expand (next v) original) :
    Agrees expand (read data start width index next) original := by
  unfold read
  split
  · rename_i guard
    cases h : data[start + index.toNat]? with
    | some v =>
      apply ok v guard.1
      rw [List.getElem?_take, ite_eq_left guard.2, List.getElem?_drop, Array.getElem?_toList, h]
    | none => trivial
  · trivial

variable (step : State → Item → Except Answer State)
  (invoke : Words → Item → Except (Option Answer) Words)
  (ok : ∀ w x, Agrees expand (invoke w x) (step (expand w) x))

-- Both folds are ordered. The seed is carried through the callback, with
-- neither reassociation nor a requirement that the callback always resume.
include ok in
theorem fold (initial : Words) (items : List Item) :
    Affine.speculate step invoke expand initial items = items.foldlM step (expand initial) := by
  refine (Affine.speculate_exact step invoke expand ?_ ?_ initial items).trans ?_
  · intro s x t h
    simpa only [Agrees, h] using ok s x
  · intro s x a h
    simpa only [Agrees, h] using ok s x
  · generalize expand initial = s
    induction items generalizing s with
    | nil => rfl
    | cons x xs ih =>
      rw [run, List.foldlM_cons]
      cases step s x with
      | error => rfl
      | ok t => exact ih t

-- A gathered fold is allowed to choose its next index from the current
-- accumulator, so the order of reads need not be known in advance.
theorem gather {α : Type} (data : Array α) (start width : Nat)
    (index : Words → Item → Int) (next : Words → Item → α → Except (Option Answer) Words)
    (hit : ∀ w x v, 0 ≤ index w x →
      ((data.toList.drop start).take width)[(index w x).toNat]? = some v →
      Agrees expand (next w x v) (step (expand w) x))
    (initial : Words) (items : List Item) :
    Affine.speculate step (fun w x => read data start width (index w x) (next w x))
      expand initial items = items.foldlM step (expand initial) :=
  fold expand step _ (fun w x => column expand data start width _ _ _ (hit w x)) initial items

-- A counted self tail call can compute the current item from its
-- iteration number. The cursor and carried arguments advance together.
def recur (item : Nat → Item) : Nat → Nat → State → Except Answer State
  | 0, _, s => .ok s
  | n + 1, i, s => match step s (item i) with
    | .ok t => recur item n (i + 1) t
    | .error a => .error a

include ok in
theorem tail (item : Nat → Item) (count start : Nat) (initial : Words) :
    Affine.speculate step invoke expand initial ((List.range' start count).map item) =
      recur step item count start (expand initial) := by
  rw [fold expand step invoke ok]
  generalize expand initial = s
  induction count generalizing start s with
  | zero => rfl
  | succ n ih =>
    rw [recur, List.range'_succ, List.map_cons, List.foldlM_cons]
    cases step s (item start) with
    | error => rfl
    | ok t => exact ih (start + 1) t

-- A call that finishes its owner does not enter the caller's suffix.
-- On normal return we need evidence for just the delivered arguments.
theorem bind {Temp Result : Type} (deliver : Temp → Result)
    (call : Except (Option Answer) Temp) (original : Except Answer Result)
    (k : Temp → Except (Option Answer) Words) (resume : Result → Except Answer State)
    (called : Agrees deliver call original)
    (returned : ∀ v, call = .ok v → Agrees expand (k v) (resume (deliver v))) :
    Agrees expand (call >>= k) (original >>= resume) := by
  cases h : call with
  | ok v =>
    have ret : original = .ok (deliver v) := by simpa only [Agrees, h] using called
    rw [ret]
    exact returned v h
  | error e =>
    cases e with
    | none => trivial
    | some a =>
      have stop : original = .error a := by simpa only [Agrees, h] using called
      rw [stop]
      rfl

-- The second component is the handler state. The caller keeps its own
-- value across the call but can continue only with the returned handler.
-- A miss in either part replays the fold from the original pair.
theorem inline_fold {Temp Result H Handler : Type} (deliver : Temp → Result) (handler : H → Handler)
    (call : Words × H → Item → Except (Option Answer) (Temp × H))
    (original : State × Handler → Item → Except Answer (Result × Handler))
    (k : Words → Item → Temp × H → Except (Option Answer) (Words × H))
    (resume : State → Item → Result × Handler → Except Answer (State × Handler))
    (called : ∀ p x, Agrees (Prod.map deliver handler) (call p x)
      (original (Prod.map expand handler p) x))
    (returned : ∀ p x q, call p x = .ok q → Agrees (Prod.map expand handler) (k p.1 x q)
      (resume (expand p.1) x (Prod.map deliver handler q)))
    (initial : Words × H) (items : List Item) :
    Affine.speculate (fun p x => original p x >>= resume p.1 x)
      (fun p x => call p x >>= k p.1 x) (Prod.map expand handler) initial items =
      items.foldlM (fun p x => original p x >>= resume p.1 x) (Prod.map expand handler initial) := by
  apply fold
  intro p x
  exact Callback.bind (Prod.map expand handler) (Prod.map deliver handler) _ _ _ _
    (called p x) (returned p x)

-- A non-tail call descends one level before it applies the caller's
-- operation. frame i gives the caller's operand at distance i from the
-- base case. It can refer to the original immutable environment.
def descend (frame : Nat → Item) (seed : State) : Nat → Except Answer State
  | 0 => .ok seed
  | n + 1 => do
    let inner ← descend frame seed n
    step inner (frame (n + 1))

-- Return in order from the innermost frame. No arithmetic operation or
-- guard is moved across another, even if a frame fails or cuts the run.
include ok in
theorem unwind (frame : Nat → Item) (depth : Nat) (initial : Words) :
    Affine.speculate step invoke expand initial ((List.range' 1 depth).map frame) =
      descend step frame (expand initial) depth := by
  rw [fold expand step invoke ok]
  induction depth with
  | zero => rfl
  | succ n ih =>
    rw [descend, List.range'_concat, List.map_append, List.foldlM_append, ih]
    simp [Nat.add_comm 1]

end Callback

end

-- Paths for one continuation in a finite arm. Leaves count known
-- direct uses. Escapes, indirect calls and unbounded repetition need
-- separate justification before they can be represented here.
namespace Uses

inductive Path where
  | direct (count : Nat)
  | seq (a b : Path)
  | branch (a b : Path)

def bounds : Path → Nat × Nat
  | .direct n => (n, n)
  | .seq a b => ((bounds a).1 + (bounds b).1, (bounds a).2 + (bounds b).2)
  | .branch a b => (min (bounds a).1 (bounds b).1, max (bounds a).2 (bounds b).2)

inductive Runs : Path → Nat → Prop where
  | direct (n : Nat) : Runs (.direct n) n
  | seq : Runs a m → Runs b n → Runs (.seq a b) (m + n)
  | left : Runs a m → Runs (.branch a b) m
  | right : Runs b n → Runs (.branch a b) n

variable {p a b : Path} {n : Nat}

theorem within (h : Runs p n) : (bounds p).1 ≤ n ∧ n ≤ (bounds p).2 := by
  induction h with
  | direct => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | seq _ _ i j => exact ⟨Nat.add_le_add i.1 j.1, Nat.add_le_add i.2 j.2⟩
  | left _ i => exact ⟨Nat.le_trans (Nat.min_le_left ..) i.1, Nat.le_trans i.2 (Nat.le_max_left ..)⟩
  | right _ i => exact ⟨Nat.le_trans (Nat.min_le_right ..) i.1, Nat.le_trans i.2 (Nat.le_max_right ..)⟩

theorem at_most_once (h : Runs p n) (upper : (bounds p).2 ≤ 1) : n = 0 ∨ n = 1 := by
  have := (within h).2
  omega

theorem exactly_once (h : Runs p n) (single : bounds p = (1, 1)) : n = 1 := by
  have both := within h
  rw [single] at both
  exact Nat.le_antisymm both.2 both.1

theorem selected_once (h : Runs (.branch a b) n)
    (l : bounds a = (1, 1)) (r : bounds b = (1, 1)) : n = 1 :=
  exactly_once h (by rw [bounds, l, r]; rfl)

end Uses

end Yulang.RegisterLoops
