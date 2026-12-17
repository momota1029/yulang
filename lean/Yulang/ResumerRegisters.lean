import Fresh.ScriptCall

/-! Shadowed registers at a shallow resumption of a recursive call.

A layer is a logical private store with a half-open address range. The
specification consults stores by priority. The implementation keeps only
finite immutable arrays. `detached` is in innermost-first order. A body
with a separate extra region contributes two ranges. No disjointness of
the ranges, uniqueness of a handler address or linearity of shots is needed.

This models register contents. Frame selection, generation of register
indices by the compiler and choice bookkeeping are outside the model.
-/
namespace Yulang.ResumerRegisters
open Fresh Fresh.ScriptHandler

variable {α : Type}

structure Span where
  first : Nat
  size : Nat

def Span.owns (w : Span) (i : Nat) : Bool :=
  decide (w.first ≤ i ∧ i < w.first + w.size)

def Span.meets (a b : Span) : Bool :=
  decide (0 < a.size ∧ 0 < b.size ∧ a.first < b.first + b.size ∧ b.first < a.first + a.size)

theorem Span.meets_iff (a b : Span) :
    a.meets b = true ↔ ∃ i, a.owns i = true ∧ b.owns i = true := by
  simp only [meets, owns, decide_eq_true_eq]
  constructor
  · rintro ⟨pa, pb, ba, ab⟩
    exact ⟨max a.first b.first,
      ⟨Nat.le_max_left .., Nat.max_lt.mpr ⟨Nat.lt_add_of_pos_right pa, ab⟩⟩,
      ⟨Nat.le_max_right .., Nat.max_lt.mpr ⟨ba, Nat.lt_add_of_pos_right pb⟩⟩⟩
  · rintro ⟨i, ⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
    exact ⟨Nat.pos_of_lt_add_right (Nat.lt_of_le_of_lt a₁ a₂),
      Nat.pos_of_lt_add_right (Nat.lt_of_le_of_lt b₁ b₂),
      Nat.lt_of_le_of_lt a₁ b₂, Nat.lt_of_le_of_lt b₁ a₂⟩

structure Layer (α : Type) where
  span : Span
  store : Cells α

/-- Denotational lookup. The first enclosing store provides the value.
    Unowned cells refer to the current store of the resuming computation. -/
def lookup (layers : List (Layer α)) (live : Cells α) (i : Nat) : α :=
  match layers.find? (fun x => x.span.owns i) with
  | none => live i
  | some x => x.store i

def covers (layers : List (Layer α)) (i : Nat) : Bool :=
  layers.any fun x => x.span.owns i

theorem lookup_cons (l : Layer α) (ls : List (Layer α)) (live : Cells α) :
    lookup (l :: ls) live = ScriptFair.restore l.span.owns l.store (lookup ls live) := by
  funext i
  cases h : l.span.owns i <;> simp [lookup, List.find?, ScriptFair.restore, h]

theorem lookup_outside (ls : List (Layer α)) (live : Cells α) (i : Nat)
    (out : covers ls i = false) : lookup ls live i = live i := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp [covers] at out
    rw [lookup_cons]
    simp [ScriptFair.restore, out.1, ih (by simpa [covers] using out.2)]

structure Snapshot (α : Type) where
  first : Nat
  data : Array α

def Snapshot.span (s : Snapshot α) : Span := ⟨s.first, s.data.size⟩

def Snapshot.take (w : Span) (live : Cells α) : Snapshot α :=
  ⟨w.first, (List.ofFn fun j : Fin w.size => live (w.first + j.val)).toArray⟩

@[simp] theorem Snapshot.span_take (w : Span) (live : Cells α) :
    (take w live).span = w := by simp [-List.toArray_ofFn, take, span]

/-- Enumerate the destination addresses exactly once, in increasing order. -/
def Snapshot.puts (s : Snapshot α) (live : Cells α) : List (Nat × α) :=
  (List.range' s.first s.data.size).map fun i => (i, s.data[i - s.first]?.getD (live i))

def Snapshot.restore (s : Snapshot α) (live : Cells α) : Cells α :=
  writes live (s.puts live)

@[simp] theorem Snapshot.puts_length (s : Snapshot α) (live : Cells α) :
    (s.puts live).length = s.data.size := by simp [puts]

private theorem consecutive (first size : Nat) : (List.range' first size).Nodup := by
  induction size generalizing first with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range'_succ]
    refine List.nodup_cons.mpr ⟨?_, ih _⟩
    intro mem
    obtain ⟨i, _, h⟩ := List.mem_range'.mp mem
    exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self first)
      (Nat.le_add_right (first + 1) (1 * i)))) h

theorem Snapshot.restore_take (w : Span) (frozen live : Cells α) :
    (take w frozen).restore live = ScriptFair.restore w.owns frozen live := by
  have keys : ((take w frozen).puts live).map Prod.fst = List.range' w.first w.size := by
    simp [-List.toArray_ofFn, puts, take, Function.comp_def]
  funext i
  by_cases h : w.owns i = true
  · rw [ScriptFair.restore, ite_eq_left h]
    have bounds := of_decide_eq_true h
    have offset := Nat.sub_lt_left_of_lt_add bounds.1 bounds.2
    have addr := Nat.add_sub_of_le bounds.1
    refine ScriptTail.install live _ (by rw [keys]; exact consecutive _ _) i _ ?_
    apply List.mem_map.mpr
    refine ⟨i, ?_, ?_⟩
    · simp [-List.toArray_ofFn, take, List.mem_range']
      exact ⟨i - w.first, offset, addr.symm⟩
    · simp [-List.toArray_ofFn, take, offset, addr]
  · rw [ScriptFair.restore, ite_eq_right h]
    apply ScriptTail.outside
    rw [keys]
    intro mem
    obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp mem
    exact h (by simp [Span.owns, hj])

def freeze (layers : List (Layer α)) : List (Snapshot α) :=
  layers.map fun l => Snapshot.take l.span l.store

def resume (detached : List (Snapshot α)) (live : Cells α) : Cells α :=
  detached.reverse.foldl (fun cells s => s.restore cells) live

theorem resume_cons (w : Snapshot α) (ss : List (Snapshot α)) (live : Cells α) :
    resume (w :: ss) live = w.restore (resume ss live) := by
  simp [resume, List.foldl_append]

theorem resume_lookup (layers : List (Layer α)) (live : Cells α) :
    resume (freeze layers) live = lookup layers live := by
  induction layers with
  | nil => rfl
  | cons l ls ih =>
    change resume (Snapshot.take l.span l.store :: freeze ls) _ = _
    rw [resume_cons, ih, Snapshot.restore_take, lookup_cons]

theorem resume_unwind (layers : List (Layer α)) (live : Cells α) :
    resume (freeze layers) live =
      ScriptCall.unwind (layers.map fun l => (l.span.owns, l.store)).reverse live := by
  rw [resume_lookup]
  induction layers with
  | nil => rfl
  | cons l ls ih =>
    rw [lookup_cons, ih]
    simp [ScriptCall.unwind, List.foldl_append]

theorem lookup_append (xs ys : List (Layer α)) (live : Cells α) :
    lookup (xs ++ ys) live = lookup xs (lookup ys live) := by
  induction xs with
  | nil => rfl
  | cons l xs ih => rw [List.cons_append, lookup_cons, ih, lookup_cons]

/-- Forward an operation through the returning windows in execution
    order, e.g. caller, arm, then the parameters of a reinstalled handler.
    Each outgoing snapshot is taken before the corresponding overwrite. -/
def dispatch : List (Snapshot α) → Cells α → Cells α × List (Snapshot α)
  | [], live => (live, [])
  | w :: rest, live =>
    let after := dispatch rest (w.restore live)
    (after.1, Snapshot.take w.span live :: after.2)

/-- At the outside the last restoration wins. On every later shot,
    resume the private registers exactly as they were before forwarding.
    External changes made between shots survive. -/
theorem dispatch_resume (layers : List (Layer α)) (live : Cells α) :
    let out := dispatch (freeze layers) live
    out.1 = lookup layers.reverse live ∧
      ∀ now, resume out.2 now = ScriptFair.restore (covers layers) live now := by
  induction layers generalizing live with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons l ls ih =>
    let inside := ScriptFair.restore l.span.owns l.store live
    obtain ⟨outer, again⟩ := ih inside
    simp only [freeze, List.map_cons, dispatch, Snapshot.span_take, Snapshot.restore_take]
    constructor
    · rw [List.reverse_cons, lookup_append, lookup_cons]
      exact outer
    · intro now
      unfold freeze inside at again
      rw [resume_cons, Snapshot.restore_take, again]
      funext i
      cases h : l.span.owns i <;> simp [ScriptFair.restore, covers, h]

def touches (arm : Span) (ss : List (Snapshot α)) : Bool :=
  ss.any fun s => arm.meets s.span

/-- Instrument the interval test itself. One comparison per visited range,
    stopping at the first hit, independently of the arrays' lengths. -/
def scan (arm : Span) : List (Snapshot α) → Bool × Nat
  | [] => (false, 0)
  | s :: ss =>
    if arm.meets s.span then (true, 1)
    else
      let rest := scan arm ss
      (rest.1, rest.2 + 1)

def probes (arm : Span) (ss : List (Snapshot α)) : Nat := (scan arm ss).2

theorem scan_exact (arm : Span) (ss : List (Snapshot α)) :
    (scan arm ss).1 = touches arm ss ∧ probes arm ss ≤ ss.length := by
  induction ss with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons s ss ih =>
    cases hit : arm.meets s.span
    · simpa [scan, touches, probes, hit] using ih
    · simp [scan, touches, probes, hit]

theorem probes_le (arm : Span) (ss : List (Snapshot α)) : probes arm ss ≤ ss.length :=
  (scan_exact arm ss).2

theorem touches_iff (arm : Span) (ls : List (Layer α)) :
    touches arm (freeze ls) = true ↔ ∃ i, arm.owns i = true ∧ covers ls i = true := by
  simp only [touches, freeze, List.any_eq_true, List.mem_map, covers]
  constructor
  · rintro ⟨_, ⟨l, mem, rfl⟩, hit⟩
    rw [Snapshot.span_take, Span.meets_iff] at hit
    obtain ⟨i, own, covered⟩ := hit
    exact ⟨i, own, l, mem, covered⟩
  · rintro ⟨i, own, l, mem, covered⟩
    refine ⟨_, ⟨l, mem, rfl⟩, ?_⟩
    rw [Snapshot.span_take, Span.meets_iff]
    exact ⟨i, own, covered⟩

def protect (force : Bool) (arm : Span) (ss : List (Snapshot α)) (live : Cells α) :
    Option (Snapshot α) :=
  if force || touches arm ss then some (Snapshot.take arm live) else none

theorem copies (force : Bool) (arm : Span) (ss : List (Snapshot α)) (live : Cells α) :
    ((protect force arm ss live).map fun s => s.data.size).getD 0 =
      if force || touches arm ss then arm.size else 0 := by
  unfold protect
  split <;> simp [-List.toArray_ofFn, Snapshot.take]

/-- Independent logical private stores. The optional enclosing caller
    also comes from the current resumer, before any suspended body runs. -/
def privateAt (arm : Span) (caller : List Span) (i : Nat) : Bool :=
  arm.owns i || caller.any (fun w => w.owns i)

def frame (caller : List Span) (live : Cells α) : List (Layer α) :=
  caller.map fun w => ⟨w, live⟩

theorem frame_lookup (caller : List Span) (live inner : Cells α) :
    lookup (frame caller live) inner =
      ScriptFair.restore (fun i => caller.any (fun w => w.owns i)) live inner := by
  induction caller with
  | nil => rfl
  | cons w ws ih =>
    change lookup (⟨w, live⟩ :: frame ws live) _ = _
    rw [lookup_cons, ih]
    funext i
    cases h : w.owns i <;> simp [ScriptFair.restore, h]

/-- A certificate on primitive destinations, including the reply slot.
    Once one overlap forces an arm snapshot, all writes are permitted.
    Without it no primitive write may target the caller's arm. -/
def checked (force : Bool) (arm : Span) (ls : List (Layer α))
    (ws : List (Nat × α)) : Bool :=
  force || ls.any (fun x => arm.meets x.span) || ws.all (fun x => !arm.owns x.1)

theorem touches_freeze (arm : Span) (ls : List (Layer α)) :
    touches arm (freeze ls) = ls.any (fun x => arm.meets x.span) := by
  simp [touches, freeze, List.any_map, Function.comp_def]

/-- A sufficient layout check, independent of the values written. -/
theorem checked_of_ranges (force : Bool) (arm : Span) (ls : List (Layer α))
    (ws : List (Nat × α)) (ranges : List Span)
    (dest : ∀ x ∈ ws, ∃ w ∈ ranges, w.owns x.1 = true)
    (safe : ∀ w ∈ ranges, arm.meets w = true →
        (force || touches arm (freeze ls)) = true) :
    checked force arm ls ws = true := by
  unfold checked
  rw [← touches_freeze, Bool.or_eq_true]
  by_cases h : (force || touches arm (freeze ls)) = true
  · exact Or.inl h
  right
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨w, present, own⟩ := dest x mem
  cases hit : arm.owns x.1
  · rfl
  · exact (h (safe w present ((arm.meets_iff w).mpr ⟨_, hit, own⟩))).elim

/-- Always available when primitive destinations are known. -/
theorem checked_force (arm : Span) (ls : List (Layer α)) (ws : List (Nat × α)) :
    checked (ws.any fun x => arm.owns x.1) arm ls ws = true := by
  by_cases h : (ws.any fun x => arm.owns x.1) = true
  · simp [checked, h]
  · simp only [List.any_eq_true, not_exists, not_and] at h
    rw [checked, Bool.or_eq_true]
    exact Or.inr (List.all_eq_true.mpr fun x mem => by simp [h x mem])

/-- The optimized frame contains only a caller snapshot and the arm
    selected by the interval test. -/
def saved (force : Bool) (arm : Span) (caller : List Span) (ss : List (Snapshot α))
    (live : Cells α) : List (Snapshot α) :=
  (protect force arm ss live).toList ++ freeze (frame caller live)

theorem private_restore (force : Bool) (arm : Span) (caller : List Span)
    (ls : List (Layer α)) (ws : List (Nat × α)) (live : Cells α)
    (ok : checked force arm ls ws = true) :
    let inner := writes (lookup ls live) ws
    resume (saved force arm caller (freeze ls) live) inner =
      ScriptFair.restore (privateAt arm caller) live inner := by
  dsimp only
  unfold saved protect
  split
  · simp only [Option.toList_some, List.cons_append, List.nil_append]
    rw [resume_cons, Snapshot.restore_take, resume_lookup, frame_lookup]
    funext i
    cases h : arm.owns i <;> simp [ScriptFair.restore, privateAt, h]
  · rename_i miss
    rw [checked, ← touches_freeze, Bool.or_eq_true] at ok
    have writes_out : ∀ x ∈ ws, arm.owns x.1 = false := by
      simpa using List.all_eq_true.mp (ok.resolve_left miss)
    simp only [Bool.or_eq_true, not_or, touches_iff] at miss
    have outside : ∀ i, arm.owns i = true → covers ls i = false := by
      intro i owns
      exact Bool.eq_false_iff.mpr fun hit => miss.2 ⟨i, owns, hit⟩
    simp only [Option.toList_none, List.nil_append]
    rw [resume_lookup, frame_lookup]
    funext i
    cases hit : arm.owns i
    · simp [privateAt, ScriptFair.restore, hit]
    · have same := unchanged _ (lookup ls live) _ writes_out i hit
      rw [lookup_outside ls live i (outside _ hit)] at same
      simp [ScriptFair.restore, privateAt, hit, same]

/-- Read the result before reinstating the caller. The final destination
    may itself belong to a saved region or alias the source. -/
def finish (force : Bool) (arm : Span) (caller : List Span) (ss : List (Snapshot α))
    (ws : List (Nat × α)) (src dst : Nat) (live : Cells α) : Cells α :=
  let back := saved force arm caller ss live
  let inner := writes (resume ss live) ws
  writes (resume back inner) [(dst, inner src)]

theorem finish_exact (force : Bool) (arm : Span) (caller : List Span)
    (ls : List (Layer α)) (ws : List (Nat × α)) (src dst : Nat) (live : Cells α)
    (ok : checked force arm ls ws = true) :
    finish force arm caller (freeze ls) ws src dst live =
      ScriptCall.deliver (privateAt arm caller) live (writes (lookup ls live) ws) src dst := by
  unfold finish
  rw [resume_lookup]
  have rel := private_restore force arm caller ls ws live ok
  dsimp only at rel ⊢
  rw [rel]
  rfl

/-- An arbitrary sequence of shots shares the frozen continuation.
    Each takes its own snapshot of the current resumer. -/
theorem multishot_exact (force : Bool) (arm : Span) (caller : List Span)
    (ls : List (Layer α)) (shots : List (List (Nat × α))) (src dst : Nat) (live : Cells α)
    (ok : ∀ ws ∈ shots, checked force arm ls ws = true) :
    shots.foldl (fun r ws => finish force arm caller (freeze ls) ws src dst r) live =
      shots.foldl (fun r ws => ScriptCall.deliver (privateAt arm caller) r
        (writes (lookup ls r) ws) src dst) live := by
  induction shots generalizing live with
  | nil => rfl
  | cons ws rest ih =>
    simp only [List.foldl_cons]
    rw [finish_exact _ _ _ _ _ _ _ _ (ok ws (by simp))]
    apply ih
    exact fun w mem => ok w (List.mem_cons_of_mem _ mem)

def ranges (force : Bool) (arm : Span) (caller : List Span) (ss : List (Snapshot α)) :
    List Span :=
  if force || touches arm ss then arm :: caller else caller

theorem saved_ranges (force : Bool) (arm : Span) (caller : List Span)
    (ss : List (Snapshot α)) (live : Cells α) :
    saved force arm caller ss live = freeze (frame (ranges force arm caller ss) live) := by
  unfold saved protect ranges
  split <;> rfl

/-- Forwarding through a shallow return frame uses the same restoring
    order as a normal return but records the interrupted registers first. -/
def forward (force : Bool) (arm : Span) (caller : List Span) (ss : List (Snapshot α))
    (ws : List (Nat × α)) (live : Cells α) : Cells α × List (Snapshot α) :=
  let back := saved force arm caller ss live
  dispatch back.reverse (writes (resume ss live) ws)

theorem forward_exact (force : Bool) (arm : Span) (caller : List Span)
    (ls : List (Layer α)) (ws : List (Nat × α)) (live : Cells α)
    (ok : checked force arm ls ws = true) :
    let inner := writes (lookup ls live) ws
    let out := forward force arm caller (freeze ls) ws live
    out.1 = ScriptFair.restore (privateAt arm caller) live inner ∧
      ∀ now, resume out.2 now = ScriptFair.restore
        (fun i => (ranges force arm caller (freeze ls)).any (fun w => w.owns i)) inner now := by
  let bs := ranges force arm caller (freeze ls)
  let ls' := frame bs live
  have eq := saved_ranges force arm caller (freeze ls) live
  have rev : (saved force arm caller (freeze ls) live).reverse = freeze ls'.reverse := by
    rw [eq]
    simp [ls', bs, freeze]
  have rel := private_restore force arm caller ls ws live ok
  dsimp only at rel
  rw [eq, resume_lookup] at rel
  dsimp only [forward]
  rw [resume_lookup, rev]
  obtain ⟨outer, shots⟩ := dispatch_resume ls'.reverse (writes (lookup ls live) ws)
  rw [List.reverse_reverse] at outer
  refine ⟨outer.trans rel, ?_⟩
  intro now
  rw [shots]
  funext i
  simp [ScriptFair.restore, covers, ls', frame, bs, List.any_eq_true]

/-- Restore the reinstalled parameters only upon reaching their handler.
    During the resumed computation the same registers were available to
    the recursive action. Their interrupted values are in the arm copy. -/
def activate (args : Layer α) (out : Cells α × List (Snapshot α)) :
    Cells α × List (Snapshot α) :=
  ((Snapshot.take args.span args.store).restore out.1, out.2)

theorem active_exact (arm : Span) (caller : List Span)
    (ls : List (Layer α)) (ws : List (Nat × α)) (live : Cells α) (args : Layer α) :
    let inner := writes (lookup ls live) ws
    let out := activate args (forward true arm caller (freeze ls) ws live)
    out.1 = ScriptFair.restore args.span.owns args.store
        (ScriptFair.restore (privateAt arm caller) live inner) ∧
      ∀ now, resume out.2 now = ScriptFair.restore (privateAt arm caller) inner now := by
  obtain ⟨outer, shots⟩ := forward_exact true arm caller ls ws live rfl
  dsimp only [activate]
  rw [Snapshot.restore_take, outer]
  refine ⟨rfl, ?_⟩
  intro now
  simp only [ranges, Bool.true_or, ite_true, List.any_cons] at shots
  exact shots now

end Yulang.ResumerRegisters
