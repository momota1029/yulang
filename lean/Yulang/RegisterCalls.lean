import Yulang.FiniteReachability
import Yulang.MultiEvidence
import Yulang.PartialEvaluation
import Yulang.UnitCall

/-!
Register calls and shallow handlers in the independent source machine.
Data and returns are in push order. The control path below is in lookup
order. Column lookup applies when no signed boundary is being crossed.
-/
namespace Yulang.RegisterCalls

variable {α κ : Type}

-- A delimiter can cover several operations. A call without a handler
-- contributes a return PC, but never a candidate for a request.
inductive Event (κ : Type) where
  | call (pc : Nat)
  | delimiter (id : Nat) (keys : List κ)

variable [DecidableEq κ]

def column (key : κ) : List (Event κ) → List Nat
  | [] => []
  | .call _ :: rest => column key rest
  | .delimiter id keys :: rest =>
    if key ∈ keys then id :: column key rest else column key rest

def scan (key : κ) : List (Event κ) → Option Nat
  | [] => none
  | .call _ :: rest => scan key rest
  | .delimiter id keys :: rest =>
    if key ∈ keys then some id else scan key rest

theorem head_eq (key : κ) (frames : List (Event κ)) :
    (column key frames).head? = scan key frames := by
  induction frames with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | call => exact ih
    | delimiter id keys =>
      by_cases h : key ∈ keys <;> simp [column, scan, h, ih]

-- §3c.3. An explicit label identifies an installation. A nearer
-- handler for the same operation can only shadow an unlabelled call.
def addressed (key : κ) (label : Nat) : List (Event κ) → Option Nat
  | [] => none
  | .call _ :: rest => addressed key label rest
  | .delimiter id keys :: rest =>
    if key ∈ keys ∧ id = label then some id else addressed key label rest

theorem label_search (key : κ) (label : Nat) (frames : List (Event κ)) :
    (column key frames).find? (· == label) = addressed key label frames := by
  induction frames with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | call => exact ih
    | delimiter id keys =>
      by_cases has : key ∈ keys
      · by_cases same : id = label <;> simp [column, addressed, has, same, ih]
      · simp [column, addressed, has, ih]

-- §5.2–5.4, §8. The frames here are already filtered for visibility.
-- The operation key is a resolved identity. A skipped pattern forwards
-- to the next candidate, carrying the same request and source location.
-- The host transition includes either a reply or a failure. Its state
-- (e.g. buffered files) belongs to this run and is outside the packet.
section Terminal

variable {σ ρ : Type}

inductive Choice (ρ : Type) where
  | handler (installation : Nat)
  | terminal (answer : ρ)
  | unhandled

def dispatch (serve : Option (σ → ρ × σ)) (s : σ) :
    Option Nat → Choice ρ × σ
  | some i => (.handler i, s)
  | none =>
    match serve with
    | some run => let (r, next) := run s; (.terminal r, next)
    | none => (.unhandled, s)

def walk (key : κ) (matchesArm : Nat → Bool) (serve : Option (σ → ρ × σ)) (s : σ) :
    List (Event κ) → Choice ρ × σ
  | [] => dispatch serve s none
  | .call _ :: es => walk key matchesArm serve s es
  | .delimiter i keys :: es =>
    if key ∈ keys ∧ matchesArm i then (.handler i, s)
    else walk key matchesArm serve s es

theorem terminal_search (key : κ) (matchesArm : Nat → Bool)
    (serve : Option (σ → ρ × σ)) (s : σ) (frames : List (Event κ)) :
    dispatch serve s ((column key frames).find? matchesArm) =
      walk key matchesArm serve s frames := by
  induction frames with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | call => exact ih
    | delimiter i keys =>
      by_cases has : key ∈ keys
      · cases h : matchesArm i
        · simp [column, walk, has, h, ih]
        · simp [column, walk, has, h, dispatch]
      · simp [column, walk, has, ih]

theorem terminal_miss (key : κ) (matchesArm : Nat → Bool)
    (serve : σ → ρ × σ) (s : σ) (frames : List (Event κ))
    (miss : (column key frames).find? matchesArm = none) :
    walk key matchesArm (some serve) s frames =
      (.terminal (serve s).1, (serve s).2) := by
  rw [← terminal_search, miss]
  rfl

end Terminal

theorem label_resume (key : κ) (label : Nat) (saved caller : List (Event κ))
    (present : addressed key label saved = some label) :
    addressed key label (saved ++ caller) = some label := by
  induction saved with
  | nil => cases present
  | cons e es ih =>
    cases e with
    | call => exact ih present
    | delimiter id keys =>
      by_cases hit : key ∈ keys ∧ id = label
      · simp [addressed, hit.1, hit.2]
      · simp only [List.cons_append, addressed, ite_eq_right hit] at present ⊢
        exact ih present

theorem install (key : κ) (inner outer : List (Event κ)) :
    column key (inner ++ outer) = column key inner ++ column key outer := by
  induction inner with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | call => exact ih
    | delimiter id keys =>
      by_cases h : key ∈ keys <;> simp [column, h, ih]

-- Operation columns hold handler ranks. Inserting a boundary moves
-- the positions at and after the insertion by one. Their ranks and
-- the values that can be observed at those positions do not change.
theorem insert_boundary (before after : List α) (edge : α) (i : Nat) :
    (before ++ [edge] ++ after)[if i < before.length then i else i + 1]? =
      (before ++ after)[i]? := by
  by_cases h : i < before.length
  · rw [ite_eq_left h, List.append_assoc, List.getElem?_append_left h,
        List.getElem?_append_left h]
  · rw [ite_eq_right h, List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by omega), List.length_append]
    simp

-- A shallow cut consumes the whole matching installation. Resuming in
-- a fresh caller keeps every younger column, even for a different key.
theorem rebound (key other : κ) (younger caller : List (Event κ))
    (clear : column key younger = []) :
    scan key (younger ++ caller) = scan key caller ∧
    scan other (younger ++ caller) =
      (column other younger ++ column other caller).head? := by
  simp only [← head_eq, install, clear, List.nil_append, and_self]

-- Refreshing a delimiter in place changes the identity seen by
-- each of its keys. The other keys see exactly the old outer suffix.
theorem refresh (key : κ) (keys : List κ) (younger outer : List (Event κ))
    (fresh : Nat) :
    column key (younger ++ .delimiter fresh keys :: outer) =
      column key younger ++
        (if key ∈ keys then fresh :: column key outer else column key outer) := by
  rw [install, column]

-- Only a tail transfer with no other consumer of the continuation
-- may overwrite the installer's registers. The retained suffix and its
-- coordinates then agree with spilling it and restoring it into new.
theorem linear_transfer (outer old new active : List α) (reply : α)
    (same : new.length = old.length) :
    let stack := outer ++ old ++ active
    let saved := stack.drop (outer.length + old.length)
    let resumed := outer ++ new ++ saved ++ [reply]
    resumed = outer ++ new ++ active ++ [reply] ∧
      resumed.drop (outer.length + old.length) = active ++ [reply] := by
  dsimp
  rw [← List.length_append, List.drop_left]
  refine ⟨rfl, ?_⟩
  rw [List.length_append, ← same, ← List.length_append, List.append_assoc, List.drop_left]

-- An arm can both keep its continuation as data and choose an
-- immediate reply. Snapshot before changing the active prefix. The
-- other readers can install completely unrelated callers and handlers.
theorem fork_transfer (outer old new active : List α) (reply : α)
    (younger later : List (Event κ)) (key : κ) (keys : List κ) (fresh : Nat)
    (caller : List α) (other : α) (same : new.length = old.length) :
    let saved := (outer ++ old ++ active).drop (outer.length + old.length)
    (outer ++ new ++ active ++ [reply]).drop (outer.length + old.length) = saved ++ [reply] ∧
    (caller ++ saved ++ [other]).drop caller.length = active ++ [other] ∧
    column key (younger ++ .delimiter fresh keys :: later) =
      column key younger ++ (if key ∈ keys then fresh :: column key later else column key later) ∧
    column key (younger ++ later) = column key younger ++ column key later := by
  dsimp
  rw [← List.length_append, List.drop_left]
  refine ⟨?_, ?_, refresh key keys younger later fresh, install key younger later⟩
  · rw [List.length_append, ← same, ← List.length_append,
        List.append_assoc, List.drop_left]
  · rw [List.append_assoc, List.drop_left]

-- Base offsets in a suspended action are relative to the first saved
-- register. Different callers may have unrelated layouts and values.
theorem read_saved (caller saved : List α) (i : Nat) :
    (caller ++ saved)[caller.length + i]? = saved[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem rebase (caller saved : List α) (old base pc : Nat) (h : old ≤ base) :
    (caller ++ saved)[caller.length + (base - old) + pc]? =
      saved[base + pc - old]? := by
  rw [List.getElem?_append_right (by omega)]
  congr 1
  omega

-- Every invocation keeps its own stack prefix, including on recapture.
theorem recut (caller saved fresh : List α) (used : Nat) :
    (caller ++ saved.take used ++ fresh).drop caller.length = saved.take used ++ fresh := by
  rw [List.append_assoc, List.drop_left]

theorem caller_unchanged (caller saved : List α) (answer : α) :
    (caller ++ saved ++ [answer]).take caller.length = caller := by
  rw [List.append_assoc, List.take_left]

-- A packet has as many readers as there are outstanding references.
-- A shared read leaves its registers live. The last read may instead
-- move the registers into the caller, leaving an empty buffer.
def drain (caller : List α) : List α → List α × List α
  | [] => (caller, [])
  | x :: xs => drain (caller ++ [x]) xs

theorem drain_eq (caller saved : List α) :
    drain caller saved = (caller ++ saved, []) := by
  induction saved generalizing caller with
  | nil => simp [drain]
  | cons x xs ih => simp [drain, ih]

def deliver (saved : List α) (aliases : Nat) :
    List (List α × α) → List (List α) × List α
  | [] => ([], saved)
  | (caller, reply) :: rest =>
    if aliases = 0 ∧ rest = [] then
      let (stack, spare) := drain caller saved
      ([stack ++ [reply]], spare)
    else
      let (stacks, live) := deliver saved aliases rest
      ((caller ++ saved ++ [reply]) :: stacks, live)

theorem last_reference (saved : List α) (aliases : Nat) (requests : List (List α × α)) :
    deliver saved aliases requests =
      (requests.map (fun (caller, reply) => caller ++ saved ++ [reply]),
       if aliases = 0 ∧ requests ≠ [] then [] else saved) := by
  induction requests with
  | nil => simp [deliver]
  | cons x xs ih =>
    obtain ⟨caller, reply⟩ := x
    rw [deliver]
    split
    · rename_i last
      simp [last.1, last.2, drain_eq]
    · rw [ih]
      cases xs <;> simp_all

-- A return or a Leave observes the prefix and its chosen result.
-- Once the arguments have run, dropping a pure constructor above
-- that prefix cannot change any such continuation.
theorem dead_result {β : Type} (live temps : List α) (value : α)
    (read : List α → β) :
    read ((live ++ [value]).take live.length) =
      read ((live ++ temps).take live.length) := by
  rw [List.take_left, List.take_left]

theorem forward_result {β : Type} (live : List α) (value : α)
    (exit : List α → Option α → β) :
    exit ((live ++ [value]).take live.length) ((live ++ [value])[live.length]?) =
      exit live (some value) := by
  rw [List.take_left, List.getElem?_append_right (by omega)]
  simp

-- A callee returning straight to Leave reads no values from the
-- delimiter's frame. We may reuse an equally wide prefix at reentry.
theorem unread_prefix (old new live : List α) (same : new.length = old.length)
    (i : Nat) (outside : old.length ≤ i) :
    (new ++ live)[i]? = (old ++ live)[i]? := by
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right outside, same]

-- Only an absent owner is restored. In particular an invocation in the
-- defining call must keep that activation below the intervening handler.
def resumeOwners (live saved : List Nat) : List Nat :=
  live ++ saved.filter (fun i => decide (i ∉ live))

theorem owner_membership (live saved : List Nat) (i : Nat) :
    i ∈ resumeOwners live saved ↔ i ∈ live ∨ i ∈ saved := by
  simp only [resumeOwners, List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases h : i ∈ live <;> simp [h]

theorem owner_first (live saved : List Nat) (i : Nat) (h : i ∈ live) :
    i ∉ (resumeOwners live saved).drop live.length := by
  simp [resumeOwners, h]

theorem owner_again (live saved : List Nat) :
    resumeOwners (resumeOwners live saved) saved = resumeOwners live saved := by
  have noNew : saved.filter (fun i => decide (i ∉ resumeOwners live saved)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i
    simp only [List.mem_filter, decide_eq_true_eq, owner_membership]
    exact fun ⟨hs, no⟩ => no (.inr hs)
  exact (congrArg (fun ids => resumeOwners live saved ++ ids) noNew).trans
    (List.append_nil _)

-- Guards with one permission run from the smallest live identifier
-- to the largest in lookup order. Activations close in reverse order.
-- These laws hold for an arbitrary stateful visitor, even if crossing
-- a second time cancels the first crossing.
theorem merge_guards (visit : α → Nat → α) (s : α) (first m n stride : Nat) :
    (List.range' first (m + n) stride).foldl visit s =
      (List.range' (first + stride * m) n stride).foldl visit
        ((List.range' first m stride).foldl visit s) := by
  rw [← List.range'_append, List.foldl_append]

theorem merge_activations (visit : α → Nat → α) (s : α) (first m n : Nat) :
    (List.range' first (m + n)).reverse.foldl visit s =
      (List.range' first m).reverse.foldl visit
        ((List.range' (first + m) n).reverse.foldl visit s) := by
  rw [← List.range'_append_1, List.reverse_append, List.foldl_append]

-- Forcing a suspended tail resumption introduces only a return PC and
-- an environment register. No operation sees that PC. The next step
-- can inspect any saved slot and any operation column, in any caller.
theorem bypass_force {β : Type} (younger caller : List (Event κ)) (pc : Nat)
    (base saved : List α) (env answer : α)
    (next : (κ → List Nat) → (Nat → Option α) → β) :
    next (fun op => column op (younger ++ .call pc :: caller))
        (fun i => ((base ++ [env]) ++ (saved ++ [answer]))[(base ++ [env]).length + i]?) =
      next (fun op => column op (younger ++ caller))
        (fun i => (base ++ (saved ++ [answer]))[base.length + i]?) := by
  congr 1
  · funext op
    rw [install, install, column]
  · funext i
    rw [read_saved, read_saved]

-- A tail resumption can attach its pending transports to the
-- saved return when both returns go straight to the delimiter.
theorem fuse_return {β : Type} (leave : α → β) (transport : α → Nat → α) (answer : α)
    (saved current : List Nat) :
    leave ((saved ++ current).foldl transport answer) =
      leave (current.foldl transport (saved.foldl transport answer)) := by
  rw [List.foldl_append]

-- One logical call spends one unit. A tail chain can return to a
-- single physical continuation. The caller's budget is restored intact.
def descend (left : Nat) : Nat → Option Nat
  | 0 => some left
  | count + 1 => if left ≤ 1 then none else descend (left - 1) count

theorem tail_cost (left count : Nat) (positive : 0 < left) :
    descend left count = if count < left then some (left - count) else none := by
  induction count generalizing left with
  | zero => simp [descend, positive]
  | succ count ih =>
    rw [descend]
    split
    · rw [ite_eq_right (by omega)]
    · rw [ih _ (by omega)]
      split <;> split <;> first | rfl | omega | congr 1; omega

theorem restore_depth (left count rest : Nat) (positive : 0 < left)
    (ok : descend left count = some rest) : rest + count = left := by
  rw [tail_cost left count positive] at ok
  split at ok <;> simp_all <;> omega

-- Representation changes at an instruction boundary, including
-- overflow. The exact evaluator receives the *remaining* instructions.
-- A successful step can model a control transfer as well as arithmetic.
section Direct
variable {small exact instr : Type}

def interpret (step : exact → instr → exact) (state : exact) : List instr → exact
  | [] => state
  | i :: rest => interpret step (step state i) rest

def direct (expand : small → exact) (checked : small → instr → Option small)
    (step : exact → instr → exact) (s : small) : List instr → exact
  | [] => expand s
  | i :: rest =>
    match checked s i with
    | some next => direct expand checked step next rest
    | none => interpret step (expand s) (i :: rest)

theorem remaining (expand : small → exact) (checked : small → instr → Option small)
    (step : exact → instr → exact)
    (valid : ∀ s i t, checked s i = some t → step (expand s) i = expand t)
    (s : small) (trace : List instr) :
    direct expand checked step s trace = interpret step (expand s) trace := by
  induction trace generalizing s with
  | nil => rfl
  | cons i rest ih =>
    rw [direct]
    cases h : checked s i with
    | none => rfl
    | some t => simp only [interpret, valid _ _ _ h, ih]

-- A pure call has an immutable entry window. Even a failed attempt
-- after several successful reductions has no observable prefix. A
-- state includes the PC, so each checked step also agrees on branches.
def tryBlock (checked : small → instr → Option small)
    (s : small) : List instr → Option small
  | [] => some s
  | i :: rest => (checked s i).bind fun t => tryBlock checked t rest

theorem checked_block (expand : small → exact) (checked : small → instr → Option small)
    (step : exact → instr → exact)
    (valid : ∀ s i t, checked s i = some t → step (expand s) i = expand t)
    (s : small) (trace : List instr) (next : exact → α) :
    (match tryBlock checked s trace with
     | some t => next (expand t)
     | none => next (interpret step (expand s) trace)) =
       next (interpret step (expand s) trace) := by
  induction trace generalizing s with
  | nil => rfl
  | cons i rest ih =>
    rw [tryBlock]
    cases h : checked s i with
    | none => rfl
    | some t =>
      rw [interpret, valid _ _ _ h]
      exact ih t

-- A nested scalar call can add its own captured values after all
-- live environments. A return drops precisely this suffix.
theorem local_capture (saved env later : List α) (i : Nat) (live : i < env.length) :
    ((saved ++ env) ++ later)[saved.length + i]? = env[i]? ∧
    ((saved ++ env) ++ later).take (saved ++ env).length = saved ++ env := by
  constructor
  · rw [List.append_assoc, read_saved, List.getElem?_append_left live]
  · exact List.take_left

-- Name an arithmetic result once. An operand denotes an earlier
-- value, even when the original expression used the same place twice.
theorem operand_numbering (op : α → α → α) (values : List α) (left right : Nat)
    (l : left < values.length) (r : right < values.length) (later : List α) :
    (values ++ (op values[left] values[right] :: later))[values.length]? =
      some (op values[left] values[right]) := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

-- Both return paths deliver the same number of components. Copying
-- them to a fresh, disjoint result window lets the caller use a single
-- map of output positions, including repeated or permuted operands.
theorem branch_window (takeLeft : Bool) (saved left right later : List α)
    (same : left.length = right.length) (i : Nat) (live : i < left.length) :
    ((saved ++ (if takeLeft then left else right)) ++ later)[saved.length + i]? =
      (if takeLeft then left[i]? else right[i]?) := by
  rw [List.append_assoc, read_saved]
  cases takeLeft
  · exact List.getElem?_append_left (same ▸ live : i < right.length)
  · exact List.getElem?_append_left live

-- Renumbering local registers during expansion leaves the suspended
-- caller below the active window untouched.
theorem expand_window (expand : small → exact) (caller : List exact)
    (registers : List small) (pos : Nat) :
    (caller ++ registers.map expand)[caller.length + pos]? =
      registers[pos]?.map expand := by
  rw [read_saved, List.getElem?_map]

end Direct

-- A register whose final direct use has been consumed can be cleared.
-- Values already copied into another frame or a packet are separate.
theorem consume (registers : List α) (slot read : Nat) (empty : α)
    (other : slot ≠ read) :
    (registers.set slot empty)[read]? = registers[read]? := by
  simp [other]

-- A checked fold can refresh its two arguments and all intermediate
-- results without reloading the captures. The writes may include any
-- number of iterations and either side of every branch.
theorem retained_operand (registers : List α) (writes : List (Nat × α)) (read : Nat)
    (disjoint : ∀ w ∈ writes, w.1 ≠ read) :
    (writes.foldl (fun slots w => slots.set w.1 w.2) registers)[read]? =
      registers[read]? := by
  induction writes generalizing registers with
  | nil => rfl
  | cons w rest ih =>
    rw [List.foldl_cons, ih _ (fun v h => disjoint v (List.mem_cons_of_mem w h))]
    exact consume registers w.1 read w.2 (disjoint w List.mem_cons_self)

-- Immutable list views have an offset and a bound. Advancing past a
-- matched head changes neither the backing list nor a sibling view.
theorem view (xs : List α) (start len i : Nat) (h : i < len) :
    ((xs.drop start).take len)[i]? = xs[start + i]? := by
  rw [List.getElem?_take, ite_eq_left h, List.getElem?_drop]

theorem rest (xs : List α) (start len : Nat) :
    (((xs.drop start).take (len + 1)).drop 1) =
      (xs.drop (start + 1)).take len := by
  rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel]

-- A local state delimiter has a distinct identity. If it is inside a
-- cut, the selected version lives in the saved window. A state delimiter
-- below the cut continues to name a cell of the current caller.
theorem inner_state (caller saved : List α) (i : Nat) (v : α)
    (ok : i < saved.length) :
    ((caller ++ saved).set (caller.length + i) v).take caller.length = caller ∧
    ((caller ++ saved).set (caller.length + i) v)[caller.length + i]? = some v := by
  rw [List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left,
    List.take_left, read_saved]
  simp [ok]

theorem outer_state (caller saved : List α) (i : Nat) (v : α)
    (ok : i < caller.length) :
    ((caller ++ saved).set i v).take caller.length = caller.set i v ∧
    ((caller ++ saved).set i v).drop caller.length = saved := by
  rw [List.set_append_left _ _ ok]
  simp

-- Reorder a pure scalar calculation into columns. The reduction at
-- the end is still left-to-right. No associativity assumption is made.
section Blocks
variable {β γ δ : Type}

theorem column_map (f : α → β) (g : α → γ) (op : β → γ → δ)
    (xs : List α) :
    List.zipWith op (xs.map f) (xs.map g) = xs.map (fun x => op (f x) (g x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem column_fold (f : α → β) (step : γ → β → γ) (init : γ) (xs : List α) :
    (xs.map f).foldl step init = xs.foldl (fun a x => step a (f x)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a xs ih => simp [ih]

-- A nonempty traversal can postpone normalization until its final
-- store if the next step cannot observe the difference. In particular,
-- never normalize an untouched seed on an empty traversal.
theorem deferred_normalization (normal : β → β) (ordinary raw : β → α → β)
    (result : ∀ a x, ordinary a x = normal (raw a x))
    (hidden : ∀ a x, normal (raw (normal a) x) = normal (raw a x))
    (seed : β) (first : α) (rest : List α) :
    (first :: rest).foldl ordinary seed = normal ((first :: rest).foldl raw seed) := by
  have suffix : ∀ a, rest.foldl ordinary (normal a) = normal (rest.foldl raw a) := by
    induction rest with
    | nil =>
      intro a
      rfl
    | cons x xs ih =>
      intro a
      rw [List.foldl_cons, List.foldl_cons, result, hidden, ih]
  rw [List.foldl_cons, List.foldl_cons, result, suffix]

-- A closed form describes the reachable prefixes, including every
-- component of a tuple. The step hypothesis must hold for the actual
-- rounded transition, not just for the corresponding real expression.
theorem certified_prefix (input : Nat → α) (next : β → α → β)
    (value : Nat → β) (n : Nat)
    (step : ∀ i, i < n → next (value i) (input i) = value (i+1)) :
    ((List.range n).map input).foldl next (value 0) = value n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append,
      ih (fun i h => step i (Nat.lt_succ_of_lt h))]
    exact step n (Nat.lt_succ_self n)

-- A first step can establish a narrower enclosure for the rest of
-- a nonempty segment. Its result is available to the next segment
-- without assuming that all intermediate states are identical.
theorem invariant_segment (step : β → α → Option β) (P : β → Prop)
    (init : β) (first : α) (rest : List α)
    (enter : ∃ s, step init first = some s ∧ P s)
    (closed : ∀ x ∈ rest, ∀ s, P s → ∃ t, step s x = some t ∧ P t) :
    ∃ t, (first :: rest).foldlM step init = some t ∧ P t := by
  obtain ⟨s, eq, hs⟩ := enter
  simp only [List.foldlM_cons, eq]
  change ∃ t, rest.foldlM step s = some t ∧ P t
  clear eq
  induction rest generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons x xs ih =>
    obtain ⟨t, h, ht⟩ := closed x (by simp) s hs
    simp only [List.foldlM_cons, h]
    exact ih (fun y hy => closed y (List.mem_cons_of_mem x hy)) t ht

-- A checked transition stays inside an enclosure for every prefix.
-- If the actual last row forces one value throughout that enclosure,
-- every execution starting inside it finishes with that value.
theorem final_invariant (step : β → α → Option β) (P : β → Prop)
    (init final : β) (front : List α) (last : α) (initial : P init)
    (closed : ∀ x ∈ front, ∀ s, P s → ∃ t, step s x = some t ∧ P t)
    (finish : ∀ s, P s → step s last = some final) :
    (front ++ [last]).foldlM step init = some final := by
  induction front generalizing init with
  | nil => simp [finish init initial]
  | cons x xs ih =>
    obtain ⟨t, eq, ht⟩ := closed x (by simp) init initial
    simp only [List.cons_append, List.foldlM_cons, eq]
    exact ih t ht (fun y h => closed y (List.mem_cons_of_mem x h))

-- Work in integer multiples of one binary unit. Rotate the lane
-- that receives the next contribution. No monotonicity of the input
-- is needed. Exact representation of each partial sum is separate.
def addLane : List Int → Int → List Int
  | [], x => [x]
  | a :: rest, x => rest ++ [a + x]

theorem lane_sum (xs lanes : List Int) :
    (xs.foldl addLane lanes).sum = xs.foldl (· + ·) lanes.sum := by
  induction xs generalizing lanes with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    have step : (addLane lanes x).sum = lanes.sum + x := by
      cases lanes <;> simp [addLane, List.sum_append] <;> omega
    rw [step]

-- Integer moment identities before division by the fixed denominator.
-- Subtracting two such prefix values covers any consecutive window.
theorem index_sum (n : Nat) :
    2 * ((List.range n).map (fun i : Nat => (i : Int))).sum = (n : Int) * (n - 1 : Int) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.add_zero, Int.natCast_succ]
    grind

theorem index_square_sum (n : Nat) :
    6 * ((List.range n).map (fun i : Nat => (i : Int) * i)).sum =
      (n : Int) * (n - 1 : Int) * (2 * n - 1 : Int) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.add_zero, Int.natCast_succ]
    grind

-- A later component may read both sides of an earlier update.
-- Preserve each pair of inputs, including the seed at index zero.
def beforeAfter (first : β → α → β) : β → List α → List (β × α × β)
  | _, [] => []
  | s, x :: xs =>
    let next := first s x
    (s, x, next) :: beforeAfter first next xs

theorem ordered_scans (first : β → α → β) (second : γ → β → α → β → γ)
    (s : β) (t : γ) (xs : List α) :
    xs.foldl (fun (a, b) x => (first a x, second b a x (first a x))) (s, t) =
    (xs.foldl first s,
      (beforeAfter first s xs).foldl (fun z (a, x, next) => second z a x next) t) := by
  induction xs generalizing s t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, beforeAfter]
    exact ih _ _

theorem append_each (xs : List α) (f : α → β) (init : List β) :
    xs.foldl (fun acc x => acc ++ [f x]) init = init ++ xs.map f := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih => simp [ih]

-- A fold may only inspect the current item and conditionally extend
-- its prefix. The prefix can already contain earlier selected rows.
theorem append_selected (xs : List α) (keep : α → Bool) (f : α → β) (init : List β) :
    xs.foldl (fun acc x => if keep x then acc ++ [f x] else acc) init =
      init ++ (xs.filter keep).map f := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih => cases h : keep a <;> simp [h, ih]

-- An exit that records one item and leaves the loop can be implemented
-- by reading a pure mask up to its first true bit.
theorem first_marked (test : α → Bool) (xs : List α) :
    ((xs.map test).zip xs).findSome? (fun (b, x) => if b then some x else none) =
      xs.find? test := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp [h, ih]

-- A consecutive list is represented by its start and length. Require
-- the end-to-end translation for every index, not only the endpoints.
theorem translated_range (first next : Int) (n : Nat) (f : Int → Int)
    (translated : ∀ i : Nat, i < n → f (first + i) = next + i) :
    ((List.range n).map (fun i : Nat => first + i)).map f =
      (List.range n).map (fun i : Nat => next + i) := by
  rw [List.map_map]
  exact List.map_congr_left fun i h => translated i (List.mem_range.mp h)

-- A conditional can be evaluated as three columns when all three
-- computations are pure and representable. No such requirement is
-- imposed on the continuation after an unsuccessful block.
theorem column_choice (test : α → Bool) (yes no : α → β) (xs : List α) :
    List.zipWith (fun b (v : β × β) => if b then v.1 else v.2) (xs.map test)
      ((xs.map yes).zip (xs.map no)) =
    xs.map (fun x => if test x then yes x else no x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

section Commit
variable {M : Type → Type} [Monad M] [LawfulMonad M]

-- One row can combine reads from several immutable columns. A checked
-- gather need not visit adjacent or distinct indices. The step must
-- be pure for each successful read, including on a repeated index.
theorem gathered_fold (read : α → Option β) (step : γ → α → M γ)
    (update : γ → α × β → γ)
    (valid : ∀ s i row, read i = some row → step s i = pure (update s (i, row)))
    (indices : List α) (rows : List β) (init : γ)
    (ok : indices.mapM read = some rows) :
    indices.foldlM step init = pure ((indices.zip rows).foldl update init) := by
  induction indices generalizing rows init with
  | nil =>
    change some [] = some rows at ok
    cases ok
    rfl
  | cons i is ih =>
    rw [List.mapM_cons] at ok
    cases h : read i with
    | none => simp [h] at ok
    | some row =>
      cases hs : is.mapM read with
      | none => simp [h, hs] at ok
      | some tail =>
        simp [h, hs] at ok
        subst rows
        rw [List.foldlM_cons, valid _ _ _ h, pure_bind]
        exact ih tail _ hs

-- The state can be a running sum or a private output prefix. An
-- implementation may decline to commit even a representable block.
theorem checked_prefix (attempt : γ → α → Option γ) (step : β → α → M β)
    (expand : γ → β)
    (valid : ∀ a x b, attempt a x = some b → step (expand a) x = pure (expand b))
    (committed rest : List α) (start finish : γ)
    (ok : committed.foldlM attempt start = some finish) :
    (committed ++ rest).foldlM step (expand start) = rest.foldlM step (expand finish) := by
  induction committed generalizing start with
  | nil =>
    change some start = some finish at ok
    cases ok
    rfl
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases h : attempt start x with
    | none => simp [h] at ok
    | some next =>
      simp only [h, Option.bind_eq_bind, Option.bind_some] at ok
      rw [List.cons_append, List.foldlM_cons, valid _ _ _ h, pure_bind]
      exact ih next ok

-- All fields see the same incoming tuple. A successful step can
-- permute them or use any field more than once. There is no claim
-- that writing a field in place before reading the others is valid.
omit [DecidableEq κ] in
theorem carry_fields (read : β → κ → γ) (step : β → α → M β)
    (update : (κ → γ) → α → Option (κ → γ))
    (valid : ∀ state x fields, update (read state) x = some fields →
      ∃ next, step state x = pure next ∧ ∀ i, read next i = fields i)
    (xs : List α) (init : β) (last : κ → γ)
    (ok : xs.foldlM update (read init) = some last) :
    ∃ out, xs.foldlM step init = pure out ∧ read out = last := by
  induction xs generalizing init with
  | nil =>
    change some (read init) = some last at ok
    exact ⟨init, rfl, Option.some.inj ok⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases h : update (read init) x with
    | none => simp [h] at ok
    | some fields =>
      simp only [h, Option.bind_eq_bind, Option.bind_some] at ok
      obtain ⟨next, done, same⟩ := valid init x fields h
      rw [List.foldlM_cons, done, pure_bind]
      exact ih next (by rw [funext same, ok])

-- Any failed test sends the whole uncommitted loop to the original
-- step, which retains the order and the first observable failure.
theorem checked_all (test : α → Bool) (step : β → α → M β) (s : β)
    (silent : ∀ x, test x = true → step s x = pure s) (xs : List α) :
    (if xs.all test then pure s else xs.foldlM step s) = xs.foldlM step s := by
  split
  · rename_i ok
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at ok
      rw [List.foldlM_cons, silent x ok.1, pure_bind]
      exact ih ok.2
  · rfl

-- Grouping by row preserves the order of cells, including the first
-- failure. This does not require an associative reduction.
theorem fold_rows (step : β → α → M β) (init : β) (rows : List (List α)) :
    rows.foldlM (fun state row => row.foldlM step state) init =
    rows.flatten.foldlM step init := by
  induction rows generalizing init with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.foldlM_cons, List.flatten_cons, List.foldlM_append, ih]

-- Cover every input by an interval on which the body succeeds without
-- altering the state. A branch of the body outside it may still abort.
theorem bounded_loop (xs : List Int) (lo hi : Int) (step : β → Int → M β) (s : β)
    (bounds : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi)
    (silent : ∀ x, lo ≤ x → x ≤ hi → step s x = pure s) :
    xs.foldlM step s = pure s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := bounds x (by simp)
    rw [List.foldlM_cons, silent x h.1 h.2, pure_bind]
    exact ih fun y hy => bounds y (List.mem_cons_of_mem _ hy)

end Commit

-- On failure only a complete prefix has been committed. Continue the
-- scalar loop on the suffix, starting with the actual accumulator.
theorem block_resume (step : β → α → β) (init acc : β) (xs : List α) (done : Nat)
    (completed : (xs.take done).foldl step init = acc) :
    (xs.drop done).foldl step acc = xs.foldl step init := by
  rw [← completed, ← List.foldl_append, List.take_append_drop]

-- A captured environment can be fixed for the whole fold. No
-- associativity, commutativity or restriction on uses of the accumulator.
def reduceChecked (tryStep : γ → α → Option γ) (step : β → α → β)
    (expand : γ → β) (acc : γ) : List α → β
  | [] => expand acc
  | x :: xs =>
    match tryStep acc x with
    | some next => reduceChecked tryStep step expand next xs
    | none => (x :: xs).foldl step (expand acc)

theorem reduce_checked (tryStep : γ → α → Option γ) (step : β → α → β)
    (expand : γ → β) (acc : γ) (xs : List α)
    (valid : ∀ a x b, tryStep a x = some b → expand b = step (expand a) x) :
    reduceChecked tryStep step expand acc xs = xs.foldl step (expand acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [reduceChecked]
    cases h : tryStep acc x with
    | none => rfl
    | some b => simp only [ih, valid _ _ _ h, List.foldl_cons]

-- The first unrepresentable element is still part of the ordinary
-- traversal. The completed prefix is immutable, including when the
-- remaining callback suspends and its continuation is used again.
def mapChecked {M : Type → Type} [Monad M] (attempt : α → Option γ)
    (apply : α → M β) (expand : γ → β) : List α → M (List β)
  | [] => pure []
  | x :: xs =>
    match attempt x with
    | some v => do pure (expand v :: (← mapChecked attempt apply expand xs))
    | none => (x :: xs).mapM apply

theorem map_checked {M : Type → Type} [Monad M] [LawfulMonad M]
    (attempt : α → Option γ) (apply : α → M β) (expand : γ → β) (xs : List α)
    (valid : ∀ x v, attempt x = some v → apply x = pure (expand v)) :
    mapChecked attempt apply expand xs = xs.mapM apply := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mapChecked]
    cases h : attempt x with
    | none => rfl
    | some v => simp only [ih, List.mapM_cons, valid _ _ h, pure_bind]

end Blocks

section Callbacks

open UnifiedInference.PartialEvaluation (Trace thenDo done stop)

variable {n : Nat} {Key Atom A B C : Type}

-- Numeric views on a callback change only its ordinary result. In
-- particular, applying the view never invokes a suspended callback.
def onReturn (view : A → B) (body : Trace n Key Atom A) : Trace n Key Atom B :=
  thenDo body (fun x => done (view x))

theorem resume_view (view : A → B) (key : Directed.Occurrence n Key)
    (v : Atom) (k : Atom → Trace n Key Atom A) :
    onReturn view (.request key v k) =
      .request key v (fun reply => onReturn view (k reply)) := by
  rfl

theorem cut_view (view : A → B) :
    onReturn view (stop : Trace n Key Atom A) = stop := by
  rfl

theorem compose_view (f : A → B) (g : B → C) (body : Trace n Key Atom A) :
    onReturn g (onReturn f body) = onReturn (g ∘ f) body := by
  induction body with
  | pure o => cases o <;> rfl
  | request key v k ih =>
    rw [resume_view, resume_view, resume_view]
    exact congrArg (Directed.Computation.request key v) (funext ih)

-- A strict argument travels contravariantly. Every resumed return
-- travels covariantly, including a result that is itself a function.
def adapt {D : Type} (arg : A → B) (result : C → D) (call : B → Trace n Key Atom C) :=
  fun x => onReturn result (call (arg x))

theorem compose_adapter {D E F : Type} (f : A → B) (g : B → C)
    (h : D → E) (j : E → F) (call : C → Trace n Key Atom D) :
    adapt f j (adapt g h call) = adapt (g ∘ f) (j ∘ h) call := by
  funext x
  exact compose_view h j (call (g (f x)))

-- A private value can denote a callable, including an application
-- waiting for another argument. Only successful observations impose a
-- condition. In particular a request or a cut cannot count as success.
section CheckedCallbacks

variable {X Y Z : Type}

def ChecksCallback (input : A → X → Prop) (output : B → Y → Prop)
    (call : A → Trace n Key Atom B) (check : X → Option Y) : Prop :=
  ∀ a x y, input a x → check x = some y → ∃ b, call a = done b ∧ output b y

-- Crossing into and out of the call may change the general values.
-- The action on requests is arbitrary, but a pure return must survive.
theorem checks_crossing (input : A → X → Prop) (output : B → Y → Prop)
    (call : A → Trace n Key Atom B) (check : X → Option Y)
    (enter : A → A) (leave : B → B)
    (protect : Trace n Key Atom B → Trace n Key Atom B)
    (hin : ∀ a x, input a x → input (enter a) x)
    (hout : ∀ b y, output b y → output (leave b) y)
    (pure : ∀ b, protect (done b) = done b)
    (valid : ChecksCallback input output call check) :
    ChecksCallback input output
      (fun a => onReturn leave (protect (call (enter a)))) check := by
  intro a x y h ok
  obtain ⟨b, hit, out⟩ := valid _ _ _ (hin a x h) ok
  refine ⟨leave b, ?_, hout _ _ out⟩
  dsimp only
  rw [hit, pure]
  rfl

-- Compose two stages only after both arguments have been evaluated.
-- The intermediate function is related by its calls, never by identity.
theorem checks_stages (first : A → X → Prop) (second : B → Y → Prop)
    (result : C → Z → Prop)
    (call : A → Trace n Key Atom (B → Trace n Key Atom C))
    (check : X → Option (Y → Option Z))
    (valid : ChecksCallback first (ChecksCallback second result) call check)
    (b : B) (y : Y) (arg : second b y) :
    ChecksCallback first result (fun a => thenDo (call a) (fun k => k b))
      (fun x => (check x).bind (fun k => k y)) := by
  intro a x z h ok
  dsimp only at ok ⊢
  cases hit : check x with
  | none => rw [hit] at ok; contradiction
  | some next =>
    obtain ⟨k, step, related⟩ := valid _ _ _ h hit
    rw [hit] at ok
    rw [step]
    exact related b y z arg ok

-- The arguments and the current captures are part of the same input.
-- On a miss, the next check receives that input intact. The order
-- may change between calls as long as each alternative is valid.
theorem checks_fallback (input : A → X → Prop) (output : B → Y → Prop)
    (call : A → Trace n Key Atom B) (first second : X → Option Y)
    (left : ChecksCallback input output call first)
    (right : ChecksCallback input output call second) :
    ChecksCallback input output call (fun x =>
      match first x with
      | some y => some y
      | none => second x) := by
  intro a x y related ok
  dsimp only at ok
  cases hit : first x with
  | none =>
    rw [hit] at ok
    exact right a x y related ok
  | some z =>
    rw [hit] at ok
    exact left a x y related (hit.trans ok)

theorem checked_callback (input : A → X → Prop) (call : A → Trace n Key Atom B)
    (check : X → Option B) (valid : ChecksCallback input Eq call check)
    (a : A) (x : X) (arg : input a x) (next : B → Trace n Key Atom C) :
    (match check x with
     | some b => next b
     | none => thenDo (call a) next) = thenDo (call a) next := by
  cases hit : check x with
  | none => rfl
  | some b =>
    obtain ⟨_, step, rfl⟩ := valid _ _ _ arg hit
    rw [step]
    rfl

end CheckedCallbacks

-- §3.6. Both spellings of an optional branch can suspend in the
-- condition. Each reply selects a body independently.
def optional (test : Trace n Key Atom Bool) (body : Trace n Key Atom A) :=
  thenDo test (fun b => if b then onReturn some body else done none)

theorem optional_skip (body : Trace n Key Atom A) :
    optional (done false) body = done none := rfl

theorem optional_body (body : Trace n Key Atom A) :
    optional (done true) body = onReturn some body := rfl

theorem optional_request (key : Directed.Occurrence n Key)
    (v : Atom) (k : Atom → Trace n Key Atom Bool) (body : Trace n Key Atom A) :
    optional (.request key v k) body =
      .request key v (fun reply => optional (k reply) body) := rfl

-- §4.4. All selectors read the same evaluated receiver. A suspended
-- selector has already run its prefix and retains the remaining order.
def projectAll (receiver : A) :
    List (A → Trace n Key Atom B) → Trace n Key Atom (List B)
  | [] => done []
  | f :: rest => thenDo (f receiver) fun y => onReturn (y :: ·) (projectAll receiver rest)

theorem project_receiver (key : Directed.Occurrence n Key) (v : Atom)
    (k : Atom → Trace n Key Atom A) (fs : List (A → Trace n Key Atom B)) :
    thenDo (.request key v k) (fun r => projectAll r fs) =
      .request key v (fun x => thenDo (k x) (fun r => projectAll r fs)) := rfl

theorem project_request (receiver : A) (key : Directed.Occurrence n Key) (v : Atom)
    (k : Atom → Trace n Key Atom B) (f : A → Trace n Key Atom B)
    (fs : List (A → Trace n Key Atom B)) (h : f receiver = .request key v k) :
    projectAll receiver (f :: fs) = .request key v (fun x =>
      thenDo (k x) fun y => onReturn (y :: ·) (projectAll receiver fs)) := by
  rw [projectAll, h]
  rfl

-- A hole may stop, suspend, or resume with different text. The
-- accumulated prefix is private to the continuation of this reply.
def appendText (acc : List A) : List (Trace n Key Atom (List A)) → Trace n Key Atom (List A)
  | [] => done acc
  | x :: xs => thenDo x fun part => appendText (acc ++ part) xs

def gatherText (slots : List (List A)) :
    List (Trace n Key Atom (List A)) → Trace n Key Atom (List A)
  | [] => done slots.flatten
  | x :: xs => thenDo x fun part => gatherText (slots ++ [part]) xs

theorem gather_text (slots : List (List A)) (xs : List (Trace n Key Atom (List A))) :
    gatherText slots xs = appendText slots.flatten xs := by
  induction xs generalizing slots with
  | nil => rfl
  | cons x xs ih =>
    rw [gatherText, appendText]
    apply congrArg (thenDo x)
    funext part
    rw [ih, List.flatten_append]
    simp

-- A fold owns a private accumulator slot. Only the supplied
-- argument is visible to the step. All normal returns (including
-- several replies to the same request) overwrite the slot before
-- continuing. A stop never observes the private window.
theorem move_accumulator (pre post : List A) (acc empty : A)
    (step : A → Trace n Key Atom A) :
    onReturn (fun x => (pre ++ acc :: post).set pre.length x) (step acc) =
      onReturn (fun x => (pre ++ empty :: post).set pre.length x) (step acc) := by
  have same : (fun x => (pre ++ acc :: post).set pre.length x) =
      (fun x => (pre ++ empty :: post).set pre.length x) := by
    funext x
    rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega),
        Nat.sub_self]
    rfl
  rw [same]

end Callbacks

-- A solved operand index ranges over the whole parameter list.
-- Split off one partial application. Repeating the equality handles
-- any number of earlier pattern stages, including absent inputs.
theorem stage_input (here rest : List α) (i : Nat) :
    (here ++ rest)[i]? = if i < here.length then here[i]? else rest[i - here.length]? := by
  split
  · exact List.getElem?_append_left (by omega)
  · exact List.getElem?_append_right (by omega)

-- Each opening replaces just the dictionary suffix of a closure.
-- A capture and a demand can have the same index in their own lists.
theorem local_width_slots (captures old fresh : List α) (slot : Nat) :
    let env := (captures ++ old).take captures.length ++ fresh
    (∀ i, i < captures.length → env[i]? = captures[i]?) ∧
      env[captures.length + slot]? = fresh[slot]? := by
  dsimp only
  rw [List.take_left]
  constructor
  · exact fun i h => List.getElem?_append_left h
  · rw [List.getElem?_append_right (by omega)]
    simp

-- The chain int ≤ rat ≤ float can be indexed by natural numbers.
-- Replacing a prefix of the demand with a single witness at the
-- call boundary commutes with all remaining joins.
def width (lower : Nat) (inputs : List Nat) := inputs.foldl Nat.max lower

theorem width_raise (outer lower : Nat) (inputs : List Nat) :
    width (max outer lower) inputs = max outer (width lower inputs) := by
  induction inputs generalizing lower with
  | nil => rfl
  | cons head tail ih =>
    change width (max (max outer lower) head) tail = max outer (width (max lower head) tail)
    rw [Nat.max_assoc, ih]

theorem pass_width (outer localLower : Nat) (before after : List Nat) :
    width (max outer localLower) (before ++ after) =
      width (max (width outer before) localLower) after := by
  unfold width
  rw [List.foldl_append]
  change width (width (max outer localLower) before) after = _
  rw [Nat.max_comm outer localLower, width_raise, Nat.max_comm localLower]
  rfl

theorem share_width (lower left right : Nat) (before after : List Nat) :
    width (max (max lower left) right) (before ++ after) =
      max (width (max lower left) before) (width (max lower right) after) := by
  rw [pass_width, width_raise, width_raise lower left, width_raise lower right]
  omega

-- §3.3. A strict, already evaluated actual can have different shapes
-- at different invocations of the same source site. Keep every
-- application stage. In particular the default record is itself a call.
open UnitCall in
theorem first_actual (step : β → Argument α → β) (callee : β)
    (first : Argument α) (rest : List (Argument α)) :
    (plan true (first :: rest)).foldl step callee =
      rest.foldl step (step (match first with
        | .record _ => callee
        | _ => step callee (.record [])) first) := by
  cases first <;> rfl

-- A checked site may return a scalar on one call and a numeric column
-- on another. Absence of a column is an observation, even when the
-- first call returned no column and there is no entry in the sparse table.
theorem common_representation [DecidableEq α] (initial : Option α)
    (observations : List (Option α)) (plan : α) :
    observations.foldl (fun a b => if a = b then a else none) initial = some plan ↔
      initial = some plan ∧ ∀ v ∈ observations, v = some plan := by
  induction observations generalizing initial with
  | nil => simp
  | cons head rest ih =>
    rw [List.foldl_cons, ih]
    simp only [List.forall_mem_cons]
    split <;> grind

-- A use observes the payload's rank after a branch. Its checked
-- operator may require a greater rank than either selected payload.
-- A single floor can cover every checked invocation exactly when
-- it belongs to the intersection of the following intervals.
theorem use_width (guaranteed required floor : Nat) (h : guaranteed ≤ required) :
    ((if guaranteed < required then required else 0) ≤ floor ∧ floor ≤ required) ↔
      ∀ actual, guaranteed ≤ actual → actual ≤ required → max actual floor = required := by
  constructor
  · intro bounds actual lo hi
    split at bounds <;> omega
  · intro valid
    have eq := valid guaranteed (Nat.le_refl _) h
    split <;> omega

theorem use_width_intersect (a b c d floor : Nat) :
    (max a c ≤ floor ∧ floor ≤ min b d) ↔
      ((a ≤ floor ∧ floor ≤ b) ∧ (c ≤ floor ∧ floor ≤ d)) := by
  omega

-- Widening only the left operand is enough for binary dispatch.
-- No claim is made about the original unconverted payload's rendering.
theorem widen_left (x y floor : Nat) :
    max (max x floor) y = max (max x y) floor := by omega

-- §6.1–3. An entry carries the methods selected at its application
-- site. A suspended callee keeps its dictionary across rebasing.
-- Two equal selectors can have different entries in two environments.
theorem resume_dictionary (caller saved : List (List α)) (row : List α)
    (base slot : Nat) (bound : saved[base]? = some row) :
    ((caller ++ saved)[caller.length + base]?.bind fun env => env[slot]?) = row[slot]? := by
  rw [read_saved, bound]
  rfl

theorem relay_dictionary (caller saved : List (List α)) (row : List α)
    (base slot : Nat) (entry : α) (bound : saved[base]? = some row)
    (selected : row[slot]? = some entry) :
    ((caller ++ saved)[caller.length + base]?.bind fun env => env[slot]?) = some entry := by
  rw [resume_dictionary caller saved row base slot bound, selected]

-- A dictionary may instead carry the floor for an operation whose
-- different invocations have no common admissible floor.
theorem resume_width (caller saved : List (List Nat)) (row : List Nat)
    (base slot k g r actual : Nat) (bound : saved[base]? = some row)
    (selected : row[slot]? = some k) (lo : g ≤ actual) (hi : actual ≤ r)
    (valid : (if g < r then r else 0) ≤ k ∧ k ≤ r) :
    (((caller ++ saved)[caller.length + base]?.bind fun env => env[slot]?).map
      (max actual)) = some r := by
  rw [relay_dictionary caller saved row base slot k bound selected, Option.map_some]
  exact congrArg some ((use_width g r k (Nat.le_trans lo hi)).mp valid actual lo hi)

-- A wrapper may pass the already bound dictionary as one of its own
-- slots. Neither offset depends on the registers of the resumer.
theorem relay_nested_dictionary (caller saved : List (List (List α)))
    (outer : List (List α)) (inner : List α) (base via slot : Nat)
    (bound : saved[base]? = some outer) (link : outer[via]? = some inner) :
    (((caller ++ saved)[caller.length + base]?.bind fun env => env[via]?).bind
      fun env => env[slot]?) = inner[slot]? := by
  rw [relay_dictionary caller saved outer base via inner bound link]
  rfl

-- Closure conversion may move an evidence slot through several local
-- functions. Other captures and the destination index can differ on
-- every edge. A shared capture has the same decomposition as a new one.
inductive Captured (row : List α) (slot : Nat) : List α → Nat → Prop where
  | here : Captured row slot row slot
  | step {env : List α} {i : Nat} (path : Captured row slot env i)
      (before after : List α) (entry : α) (read : env[i]? = some entry) :
      Captured row slot (before ++ entry :: after) before.length

theorem captured_dictionary (caller saved : List (List α)) (row env : List α)
    (base slot index : Nat) (path : Captured row slot env index)
    (bound : saved[base]? = some env) :
    ((caller ++ saved)[caller.length + base]?.bind fun e => e[index]?) = row[slot]? := by
  rw [resume_dictionary caller saved env base index bound]
  clear bound
  induction path with
  | here => rfl
  | step _ before after entry read ih =>
    rw [← ih, read]
    simp

-- A lowered open loop marks the edges which require a pending
-- return. A transfer to another member or a direct jump can leave
-- the budget untouched. Counts are independent of frame reuse.
def openDepth (left : Nat) : List Bool → Option Nat
  | [] => some left
  | false :: rest => openDepth left rest
  | true :: rest => if left ≤ 1 then none else openDepth (left - 1) rest

theorem open_depth (left : Nat) (edges : List Bool) :
    openDepth left edges = descend left (edges.count true) := by
  induction edges generalizing left with
  | nil => rfl
  | cons e rest ih =>
      cases e <;> simp [openDepth, descend, ih]

theorem open_restore (left rest : Nat) (edges : List Bool) (positive : 0 < left)
    (ok : openDepth left edges = some rest) :
    rest + edges.count true = left := by
  rw [open_depth] at ok
  exact restore_depth left _ rest positive ok

-- A strict primitive has received every argument. Reading the
-- original ordered slice gives the same result as copying through an
-- identity wrapper and a second call window. The function may fail.
theorem forward_primitive (caller args : List α) (wrapper callee : α)
    (run : List α → β) :
    run ((((caller ++ [wrapper]) ++ args).drop (caller.length + 1) |>
      fun xs => (caller ++ [callee]) ++ xs).drop (caller.length + 1)) =
      run args := by
  have window (f : α) : ((caller ++ [f]) ++ args).drop (caller.length + 1) = args := by
    have size : caller.length + 1 = (caller ++ [f]).length := by simp
    rw [size, List.drop_left]
  simp only [window]

-- An arbitrary claim about the arguments, including the trace of
-- the final body, is invariant under any number of strict forwarders.
def throughWindows (live : List α) (args : List α) : List α → List α
  | [] => args
  | f :: fs => throughWindows live
      (((live ++ [f]) ++ args).drop (live.length + 1)) fs

theorem through_windows (live args wrappers : List α) (run : List α → β) :
    run (throughWindows live args wrappers) = run args := by
  induction wrappers with
  | nil => rfl
  | cons f fs ih =>
    have slot : ((live ++ [f]) ++ args).drop (live.length + 1) = args := by
      have size : live.length + 1 = (live ++ [f]).length := by simp
      rw [size, List.drop_left]
    rw [throughWindows, slot, ih]

-- A tuple continuation observes all the components in order.
-- A private result slot can instead receive the components directly.
theorem tuple_window (live fields : List α) (pack : List α → α) (openTuple : α → List α)
    (roundtrip : openTuple (pack fields) = fields) (next : List α → β) :
    next (((live ++ [pack fields]).take live.length) ++ openTuple (pack fields)) =
      next (live ++ fields) := by
  rw [List.take_left, roundtrip]

-- The first accepting tag continuation receives the payload. Later
-- arms are unreachable only when that arm cannot reject the payload.
section Tags
variable {β : Type}

def taggedCase (tag : κ) (value : α) : List (κ × (α → β)) → Option β
  | [] => none
  | (test, arm) :: rest =>
    if test = tag then some (arm value) else taggedCase tag value rest

theorem tag_window (tag : κ) (value : α) (arm : α → β)
    (before after : List (κ × (α → β)))
    (miss : ∀ entry ∈ before, entry.1 ≠ tag) :
    taggedCase tag value (before ++ ((tag, arm) :: after)) = some (arm value) := by
  induction before with
  | nil => simp [taggedCase]
  | cons entry rest ih =>
    have h := miss entry (by simp)
    rw [List.cons_append, taggedCase, ite_eq_right h]
    exact ih (fun e member => miss e (by simp [member]))

end Tags

-- §2.1. A member of a recursive group is a code label and an
-- environment. Appending free variables of later members preserves
-- every earlier slot, even after changing labels and resuming it.
theorem sibling_environment (caller : List (Nat × List α))
    (saved : List (Nat × List α)) (earlier later : List α) (entry slot : Nat)
    (live : slot < earlier.length) :
    (((caller ++ ((entry, earlier ++ later) :: saved))[caller.length]?).bind
      fun c => c.2[slot]?) = earlier[slot]? := by
  rw [List.getElem?_append_right (by omega), Nat.sub_self]
  simp [List.getElem?_append_left live]


-- §2.1–2.4. Only resolved file declarations receive position keys.
-- The local stack is in a separate namespace. A reexport reads the
-- same slot as its original label, even across later publications.
section LinkedValues

variable {Label : Type} [DecidableEq Label]

def publishValue (table : κ → Option α) (key : κ) (value : α) (i : κ) : Option α :=
  if key = i then some value else table i

-- An immutable bare alias publishes the entry, before the row for a
-- particular use is supplied. A local binding still takes precedence.
omit [DecidableEq Label] in
theorem entry_alias (before : κ → Option α) (name target : κ) (entry : α)
    (source : before target = some entry) (shadow : Option α)
    (specialize : α → Label → Option α) (site : Label) :
    ((shadow.or (publishValue before name entry name)).bind (fun f => specialize f site)) =
      ((shadow.or (before target)).bind (fun f => specialize f site)) := by
  simp [publishValue, source]

theorem linked_read (key : κ → Label) (unique : Function.Injective key)
    (bindings : List (κ × α)) (entry : κ) (localValue : Option α)
    (before : κ → Option α) (slots : Label → Option α)
    (initial : ∀ i, slots (key i) = before i) :
    localValue.or ((bindings.foldl
      (fun tbl kv => publishValue tbl (key kv.1) kv.2) slots) (key entry)) =
    localValue.or ((bindings.foldl
      (fun tbl kv => publishValue tbl kv.1 kv.2) before) entry) := by
  induction bindings generalizing before slots with
  | nil => simp [initial]
  | cons kv rest ih =>
    simp only [List.foldl_cons]
    apply ih
    intro i
    unfold publishValue
    by_cases same : kv.1 = i
    · rw [ite_eq_left (congrArg key same), ite_eq_left same]
    · rw [ite_eq_right (fun e => same (unique e)), ite_eq_right same, initial]

-- A set predicted by the checker does not have to be minimal. The
-- lowering checks every root and every reference in every retained body
-- before accepting the restricted table. References include passing a
-- closure as a value. Repeated calls do not require fresh entries.
open FiniteReachability in
theorem linked_entries {n : Nat} (deps : Adj n) (roots : List (Fin n))
    (keep : Fin n → Bool) (body : Fin n → α)
    (initial : ∀ i, i ∈ roots → keep i = true)
    (closed : ∀ i, keep i = true → ∀ j, j ∈ deps i → keep j = true) :
    ∀ i, Reach deps roots i →
      (if keep i then some (body i) else none) = some (body i) := by
  intro i path
  have active : keep i = true := by
    induction path with
    | seed h => exact initial _ h
    | step _ h ih => exact closed _ ih _ h
  rw [ite_eq_left active]

end LinkedValues

section Entry

variable {Image State Chunk Result : Type}

-- The graph before specialization may contain extra paths and reads.
-- An early success therefore certifies any pruned image. Failure is
-- inconclusive and must run the usual image check.
open FiniteReachability in
theorem ordered_subset {n : Nat} (raw linked : Adj n) (site : Fin n)
    (before after : Fin n → Nat) (ready : Nat)
    (edges : ∀ v w, w ∈ linked v → w ∈ raw v)
    (reads : ∀ v, after v ≤ before v)
    (safe : ∀ v, Reach raw [site] v → before v ≤ ready) :
    ∀ v, Reach linked [site] v → after v ≤ ready := by
  intro v path
  exact Nat.le_trans (reads v) (safe v (path.mono (fun _ h => h) edges))

-- A private initializer without callees has exactly one reachable
-- body. Its capture check may be done at publication of that body.
open FiniteReachability in
theorem ordered_leaf {n : Nat} (deps : Adj n) (site : Fin n) (need : Fin n → Nat)
    (ready : Nat) (leaf : deps site = []) :
    (∀ v, Reach deps [site] v → need v ≤ ready) ↔ need site ≤ ready := by
  constructor
  · exact fun safe => safe site (.seed (by simp))
  · intro bound v path
    have same : v = site := by
      induction path with
      | seed h => simpa using h
      | step _ h ih => simp [ih, leaf] at h
    exact same ▸ bound

-- Select an image before running it. The observation includes the
-- committed outputs, any runtime failure and a later diagnostic.
def selectEntry (fallback : Unit → Result) (execute : Image → Result) :
    Option Image → Result
  | none => fallback ()
  | some p => execute p

theorem selected_once (execute : Image → Result) (p : Image)
    (first second : Unit → Result) :
    selectEntry first execute (some p) = selectEntry second execute (some p) := rfl

theorem select_equivalent (fallback : Unit → Result) (execute : Image → Result)
    (candidate : Option Image) (observe : Result → α)
    (simulation : ∀ p, candidate = some p → observe (execute p) = observe (fallback ())) :
    observe (selectEntry fallback execute candidate) = observe (fallback ()) := by
  cases candidate with
  | none => rfl
  | some p => exact simulation p rfl

-- A failed write can commit part of a chunk. No later instruction may
-- emit output, and its error cannot cause an earlier chunk to be replayed.
def publish (write : State → Chunk → State × Bool) (s : State) :
    List Chunk → State × Bool
  | [] => (s, true)
  | x :: xs =>
    let (next, ok) := write s x
    if ok then publish write next xs else (next, false)

theorem publish_stopped (write : State → Chunk → State × Bool) (s last : State)
    (front suffix : List Chunk) (failed : publish write s front = (last, false)) :
    publish write s (front ++ suffix) = (last, false) := by
  induction front generalizing s with
  | nil => simp [publish] at failed
  | cons x xs ih =>
    simp only [List.cons_append, publish] at failed ⊢
    split at failed <;> simp_all

end Entry

end Yulang.RegisterCalls
