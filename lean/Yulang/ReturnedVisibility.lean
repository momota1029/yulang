import Yulang.RecursiveForwarding

/-!
§5.3–5.4, §10.3. Per-handler visibility for returned functions and bare shots.

The executable comparisons below read the projection of each permission on
the parent of one operation. The specification instead protects at *all*
crossings, then releases the returned scopes on the way out. Scope names can
repeat. Signed weights count every remaining denial. The Boolean criterion
is for raw sends. For incoming debt use `balance` below.

The input is the resolved crossing history and a delimiter's installation
snapshot. Extraction of this data from source, allocation of dynamic
activations, choice of guards and reachability of the suffix are separate.
-/
namespace Yulang.ReturnedVisibility

open Directed OperationalTyping
open UnifiedInference.SignedHandler (Path cross cross_key cross_weights)

abbrev History := List (Nat × Bool)

/-- Window::visible for a single candidate and parent. An origin entry
takes precedence, including a mask denying just this parent. -/
def window (origin : Option Bool) (offered : Bool) (caller installed : List Nat)
    (history : History) : Bool :=
  origin.getD (history.foldl (fun visible w =>
    if !caller.contains w.1 || installed.contains w.1 then visible && w.2 else visible) offered)

/-- Visibility::protection keeps occurrences of the denied parameters. -/
def protection (guards : History) : List Nat :=
  guards.filterMap fun g => if g.2 then none else some g.1

def blocks (installed protectedIds : List Nat) : Bool :=
  protectedIds.isEmpty || protectedIds.any (fun i => installed.contains i)

/-- Shot::route, restricted to this candidate in the active handler row. -/
def route (priorHidden ownerHidden introduced admitted : Bool)
    (installed protectedIds : List Nat) : Bool :=
  priorHidden || (introduced && (!admitted || (ownerHidden && blocks installed protectedIds)))

/-- A shallow VM frame first extends the request-local skip set, then
applies the restrictions on all sends of this operation at this shot. -/
def vmRoute (priorHidden ownerHidden introduced admitted : Bool)
    (installed protectedIds : List Nat) : Bool :=
  let bypass := if ownerHidden && introduced && blocks installed protectedIds then true else priorHidden
  if introduced && !admitted then true else bypass

theorem vm_eq_route (prior owner fresh admit : Bool) (installed ids : List Nat) :
    vmRoute prior owner fresh admit installed ids = route prior owner fresh admit installed ids := by
  unfold vmRoute route
  cases prior <;> cases owner <;> cases fresh <;> cases admit <;> cases blocks installed ids <;> rfl

variable {n : Nat} {Key : Type}

/-- Prefix permission before projecting onto an individual parent. -/
abbrev Masks (Key : Type) := List (Nat × Permission Key)

def observe (k : Key) (hs : Masks Key) : History := hs.map fun w => (w.1, w.2 k)

def inward (coord : Nat → Fin n) (hs : Masks Key) : Path n Key :=
  hs.map fun w => .protect (coord w.1) w.2

/-- Only lexical parameters outside the installation have a matching
outward transition. Packets without such a scope keep their guard. -/
def outward (coord : Nat → Fin n) (caller installed : List Nat) (hs : Masks Key) : Path n Key :=
  hs.filterMap fun w =>
    if w.1 ∈ caller ∧ w.1 ∉ installed then some (.release (coord w.1) w.2) else none

def travel (coord : Nat → Fin n) (caller installed : List Nat) (hs : Masks Key) : Path n Key :=
  outward coord caller installed hs ++ inward coord hs

/-- Independent accounting by the list of outstanding guards. -/
def pending (caller installed : List Nat) (hs : History) : List Nat :=
  protection (hs.filter fun w => !caller.contains w.1 || installed.contains w.1)

private theorem commute (p : Path n Key) (i : Fin n) (grant : Permission Key)
    (o : Occurrence n Key) : cross p (protect i grant o) = protect i grant (cross p o) := by
  induction p with
  | nil => rfl
  | cons b bs ih =>
    rw [cross, ih, cross]
    cases b <;> exact shifts_commute _ _ _ _ _ _ _

private theorem cross_append (p q : Path n Key) (o : Occurrence n Key) :
    cross (p ++ q) o = cross p (cross q o) := by
  induction p with
  | nil => rfl
  | cons b bs ih => rw [List.cons_append, cross, ih, cross]

private theorem step (coord : Nat → Fin n) (caller installed : List Nat) (hs : Masks Key)
    (i : Nat) (grant : Permission Key) (o : Occurrence n Key) :
    cross (travel coord caller installed ((i, grant) :: hs)) o =
      if i ∈ caller ∧ i ∉ installed then cross (travel coord caller installed hs) o
      else protect (coord i) grant (cross (travel coord caller installed hs) o) := by
  simp only [travel, cross_append, inward, List.map_cons, cross]
  generalize cross (List.map _ hs) o = rest
  by_cases h : i ∈ caller ∧ i ∉ installed
  · simp [outward, h, cross, Boundary.transform, commute]
  · simp [outward, h, Boundary.transform, commute]

theorem embedding (coord : Nat → Fin n) (caller installed : List Nat) (hs : Masks Key)
    (k : Key) :
    cross (travel coord caller installed hs) (raw k) =
      ofBarriers k ((pending caller installed (observe k hs)).map coord) := by
  induction hs with
  | nil => rfl
  | cons w hs ih =>
    obtain ⟨i, grant⟩ := w
    rw [step, ih, protect_ofBarriers]
    by_cases hc : i ∈ caller <;> by_cases hi : i ∈ installed <;> cases hg : grant k <;>
      simp [hc, hi, hg, pending, protection, observe]

/-- Incoming signed debt is allowed. One denied crossing cancels a
weight of -1, so consulting only the Boolean mask there would be unsound. -/
theorem balance (coord : Nat → Fin n) (caller installed : List Nat) (hs : Masks Key)
    (o : Occurrence n Key) (handled : List Key) :
    Capturable handled (cross (travel coord caller installed hs) o) ↔
      o.key ∈ handled ∧ ∀ j, o.weights j +
        (((pending caller installed (observe o.key hs)).map coord).count j : Int) = 0 := by
  simp only [Capturable, cross_key, cross_weights _ o, embedding, ofBarriers]

theorem window_pending (origin : Option Bool) (offered : Bool) (caller installed : List Nat)
    (history : History) :
    window origin offered caller installed history = true ↔
      match origin with
      | some known => known = true
      | none => offered = true ∧ pending caller installed history = [] := by
  cases origin with
  | some known => rfl
  | none =>
    induction history generalizing offered with
    | nil => simp [window, pending, protection]
    | cons w ws ih =>
      obtain ⟨i, grant⟩ := w
      change window none (if !caller.contains i || installed.contains i then offered && grant else offered)
        caller installed ws = true ↔ _
      rw [ih]
      by_cases hc : i ∈ caller <;> by_cases hi : i ∈ installed <;> cases grant <;>
        simp [hc, hi, pending, protection]

theorem window_exact (coord : Nat → Fin n) (caller installed : List Nat) (hs : Masks Key)
    (k : Key) (origin : Option Bool) (offered : Bool) :
    window origin offered caller installed (observe k hs) = true ↔
      match origin with
      | some known => known = true
      | none => offered = true ∧ Capturable [k] (cross (travel coord caller installed hs) (raw k)) := by
  rw [window_pending]
  cases origin <;> simp [embedding, ofBarriers_capture_iff]

/-- Returning across a subset of the suspended parameters cancels just
those layers. Earlier guards still surrounding the destination remain
in the path. This holds even on previously released requests. -/
theorem return_cancel (coord : Nat → Fin n) (entered remaining : List Nat) (hs : Masks Key)
    (o : Occurrence n Key) :
    cross (travel coord entered remaining hs) o =
      cross (inward coord (hs.filter fun w =>
        !entered.contains w.1 || remaining.contains w.1)) o := by
  induction hs with
  | nil => rfl
  | cons w hs ih =>
    obtain ⟨i, grant⟩ := w
    rw [step, ih]
    by_cases hc : i ∈ entered <;> by_cases hi : i ∈ remaining <;>
      simp [hc, hi, inward, cross, Boundary.transform]

/-- The callback return loop releases the newest consecutive windows only.
An intervening live window stops the loop, even when a deeper identity
is among those being left. A remaining Glob for arrow checks is neutral
on signed occurrences. -/
def pop (leaving : Nat → Bool) (hs : Masks Key) : Masks Key :=
  hs.dropWhile (fun w => leaving w.1)

def rewind (coord : Nat → Fin n) (leaving : Nat → Bool) (hs : Masks Key) : Path n Key :=
  ((hs.takeWhile (fun w => leaving w.1)).map fun w => .release (coord w.1) w.2) ++ inward coord hs

theorem pop_cancel (coord : Nat → Fin n) (leaving : Nat → Bool) (hs : Masks Key)
    (o : Occurrence n Key) :
    cross (rewind coord leaving hs) o = cross (inward coord (pop leaving hs)) o := by
  unfold rewind pop
  simp only [cross_append]
  induction hs with
  | nil => rfl
  | cons w hs ih =>
    obtain ⟨i, grant⟩ := w
    cases h : leaving i <;>
      simp [h, inward, cross, Boundary.transform, commute] at ih ⊢
    exact ih

/-- With the caller's scopes live and all existing stamps below the fresh
cut, returning to the caller leaves its entire suffix untouched. No
ordering or uniqueness is required below the first live window. -/
theorem pop_stop (before : Nat) (captured : List Nat) (newer older : Masks Key)
    (i : Nat) (grant : Permission Key) (live : i ≤ before) (outside : i ∉ captured)
    (leaves : ∀ w ∈ newer, w.1 > before ∨ w.1 ∈ captured) :
    pop (fun j => decide (j > before) || captured.contains j)
      (newer ++ (i, grant) :: older) = (i, grant) :: older := by
  induction newer with
  | nil => simp [pop, outside, Nat.not_lt.mpr live]
  | cons w ws ih =>
    have rest := ih fun v hv => leaves v (List.mem_cons_of_mem _ hv)
    rcases leaves w (by simp) with gt | mem
    · simpa [pop, gt] using rest
    · simpa [pop, mem] using rest

/-- Capture and re-enter under an unrelated caller. This is the runtime's
scope append followed by the slice at the saved caller depth. -/
def reentered (caller closure : List Nat) : List Nat :=
  (caller ++ closure.filter (fun j => !caller.contains j)).drop caller.length

theorem reentered_exact (caller closure : List Nat) (i : Nat) :
    i ∈ reentered caller closure ↔ i ∈ closure ∧ i ∉ caller := by
  simp [reentered]

theorem caller_kept (before : Nat) (caller closure : List Nat) (newer older : Masks Key)
    (i : Nat) (grant : Permission Key) (live : i ≤ before) (member : i ∈ caller)
    (leaves : ∀ w ∈ newer, w.1 > before ∨ (w.1 ∈ closure ∧ w.1 ∉ caller)) :
    pop (fun j => decide (j > before) || (reentered caller closure).contains j)
      (newer ++ (i, grant) :: older) = (i, grant) :: older := by
  apply pop_stop _ _ _ _ _ _ live
  · simp [reentered_exact, member]
  · simpa only [reentered_exact] using leaves

theorem protection_mem (i : Nat) (gs : History) :
    i ∈ protection gs ↔ (i, false) ∈ gs := by
  induction gs with
  | nil => simp [protection]
  | cons w gs ih =>
    obtain ⟨j, grant⟩ := w
    unfold protection at *
    cases grant <;> simp [ih]

private theorem unblocked (installed : List Nat) (gs : History) :
    blocks installed (protection gs) = false ↔
      protection gs ≠ [] ∧ pending (gs.map Prod.fst) installed gs = [] := by
  have none : pending (gs.map Prod.fst) installed gs = [] ↔
      ∀ i ∈ protection gs, i ∉ installed := by
    rw [List.eq_nil_iff_forall_not_mem]
    refine forall_congr' fun i => ?_
    simp only [pending, protection_mem, List.mem_filter]
    have active : (i, false) ∈ gs → i ∈ gs.map Prod.fst :=
      fun h => List.mem_map.mpr ⟨_, h, rfl⟩
    by_cases h : (i, false) ∈ gs
    · simp [h, active h]
    · simp [h]
  rw [none]
  simp [blocks]

/-- Shared invocations extend the VM protection vector without
duplicating existing identities. Static uses may append them all. -/
def merge (prior incoming : List Nat) : List Nat :=
  prior ++ incoming.filter (fun i => !prior.contains i)

theorem merge_blocks (installed prior incoming : List Nat) :
    blocks installed (merge prior incoming) = blocks installed (prior ++ incoming) := by
  have mem (i : Nat) : i ∈ merge prior incoming ↔ i ∈ prior ++ incoming := by
    by_cases h : i ∈ prior <;> simp [merge, h]
  have nil : merge prior incoming = [] ↔ prior ++ incoming = [] := by
    simp only [List.eq_nil_iff_forall_not_mem, mem]
  apply Bool.eq_iff_iff.mpr
  simp only [blocks, Bool.or_eq_true, List.any_eq_true, List.isEmpty_iff, mem, nil]

/-- The old skip set is immutable. At a new delimiter the shot's own
permission and the individual send's lexical guards both apply. Missing
lexical evidence for an owner denial denotes a probe blocking the full
interval, even if every lexical crossing happens to be permitted. -/
theorem route_exact (coord : Nat → Fin n) (installed : List Nat) (hs : Masks Key) (k : Key)
    (prior owner fresh admit : Bool) :
    route prior owner fresh admit installed (protection (observe k hs)) = false ↔
      prior = false ∧ (fresh = true → admit = true ∧
        (owner = true → protection (observe k hs) ≠ [] ∧
          Capturable [k] (cross (travel coord (hs.map Prod.fst) installed hs) (raw k)))) := by
  have allIds : (observe k hs).map Prod.fst = hs.map Prod.fst := by
    simp [observe, Function.comp_def]
  have eq := unblocked installed (observe k hs)
  rw [allIds] at eq
  cases fresh <;> cases owner <;>
    simp [route, eq, embedding, ofBarriers_capture_iff]

/-! A candidate records one resolved parent and the permission history at
its installation. Origins and opaque probe denials are fixed decisions.
The remaining candidates install a signed path in the recursive kernel. -/
inductive Site (Key : Type) where
  | callback (known : Option Bool) (offer : Bool) (caller installed : List Nat) (hs : Masks Key)
  | shot (prior owner fresh admit : Bool) (installed : List Nat) (gs : Masks Key)

/-- Visibility for a raw request before payload or arm guards. -/
def Site.visible (k : Key) : Site Key → Bool
  | .callback known offer caller installed hs => window known offer caller installed (observe k hs)
  | .shot prior owner fresh admit installed gs =>
    !vmRoute prior owner fresh admit installed (protection (observe k gs))

/-- Resolve the unconditional restrictions separately from lexical ones. -/
def Site.resolve (coord : Nat → Fin n) (k : Key) : Site Key → Option (Path n Key)
  | .callback (some known) _ _ _ _ => if known then some [] else none
  | .callback none offer caller installed hs =>
    if offer then some (travel coord caller installed hs) else none
  | .shot prior owner fresh admit installed gs =>
    if prior then none else if !fresh then some [] else if !admit then none
    else if !owner then some [] else if (protection (observe k gs)).isEmpty then none
    else some (travel coord (gs.map Prod.fst) installed gs)

theorem site_exact (coord : Nat → Fin n) (site : Site Key) (k : Key) :
    site.visible k = true ↔ ∃ path, site.resolve coord k = some path ∧
      Capturable [k] (cross path (raw k)) := by
  have base : Capturable [k] (cross ([] : Path n Key) (raw k)) :=
    ⟨List.mem_singleton_self _, fun _ => rfl⟩
  cases site with
  | callback known offer caller installed hs =>
    rw [Site.visible, window_exact coord]
    cases known with
    | some known => cases known <;> simp [Site.resolve, base]
    | none => cases offer <;> simp [Site.resolve]
  | shot prior owner fresh admit installed gs =>
    rw [Site.visible, Bool.not_eq_true', vm_eq_route, route_exact coord]
    cases prior <;> cases fresh <;> cases admit <;> cases owner <;>
      simp [Site.resolve, base]
    by_cases h : protection (observe k gs) = [] <;> simp [h]

open UnifiedInference.QualifiedExecution.RecursiveForwarding
open UnifiedInference.PartialEvaluation (Result)
open UnifiedInference.SignedHandler (back)

structure Candidate (n : Nat) (Key Atom : Type) (s : Shape) where
  key : Key
  site : Site Key
  arm : Atom → (Atom → Result n Key Atom s) → Result n Key Atom s

variable {Atom : Type} {s : Shape}

def Candidate.layer (coord : Nat → Fin n) (c : Candidate n Key Atom s) : Option (Layer n Key Atom s) :=
  (c.site.resolve coord c.key).map (fun path => ⟨path, c.key, c.arm⟩)

def stack (coord : Nat → Fin n) (cs : List (Candidate n Key Atom s)) :=
  cs.filterMap (Candidate.layer coord)

variable [DecidableEq Key]

def Candidate.hit (k : Key) (c : Candidate n Key Atom s) :=
  decide (k = c.key) && c.site.visible c.key

theorem hit_exact (coord : Nat → Fin n) (c : Candidate n Key Atom s) (k : Key) :
    c.hit k = true ↔ ∃ l, c.layer coord = some l ∧ Capturable [l.key] (cross l.path (raw k)) := by
  rw [Candidate.hit, Bool.and_eq_true, decide_eq_true_eq, site_exact coord]
  constructor
  · rintro ⟨rfl, path, ok, captures⟩
    exact ⟨⟨path, c.key, c.arm⟩, by simp [Candidate.layer, ok], captures⟩
  · rintro ⟨l, ok, cap⟩
    obtain ⟨path, yes, rfl⟩ := Option.map_eq_some_iff.mp ok
    have eq : k = c.key := by simpa [cross_key, raw] using cap.1
    exact ⟨eq, path, yes, by rw [eq] at cap; exact cap⟩

theorem passes_exactly (coord : Nat → Fin n) (cs : List (Candidate n Key Atom s)) (k : Key) :
    passes (stack coord cs) (raw k) ↔ ∀ c ∈ cs, c.hit k = false := by
  simp only [passes, stack, List.mem_filterMap, ← Bool.not_eq_true, hit_exact coord]
  constructor
  · intro h c hc
    rintro ⟨l, eq, cap⟩
    exact h l ⟨c, hc, eq⟩ cap
  · rintro h l ⟨c, hc, eq⟩ cap
    exact h c hc ⟨l, eq, cap⟩

/-- A miss restores the original request and wraps its full continuation
in just the bypassed handlers. The continuation need not return. -/
theorem miss (coord : Nat → Fin n) (cs : List (Candidate n Key Atom s)) (k : Key)
    (p : Atom) (next : Atom → Result n Key Atom s) (none : ∀ c ∈ cs, c.hit k = false) :
    through (stack coord cs) (.request (raw k) p next) =
      .request (raw k) p (fun a => through (stack coord cs) (next a)) :=
  forwarded _ _ _ _ ((passes_exactly coord cs k).mpr none)

/-- At the first hit the arm receives the original payload and a
shallow continuation. Resuming it restores the bypassed handlers;
the chosen handler itself only contributes its signed boundary path. -/
theorem first (coord : Nat → Fin n) (inner outer : List (Candidate n Key Atom s))
    (c : Candidate n Key Atom s) (k : Key) (p : Atom) (next : Atom → Result n Key Atom s)
    (skipped : ∀ d ∈ inner, d.hit k = false) (chosen : c.hit k = true) :
    ∃ path, c.site.resolve coord c.key = some path ∧
      through (stack coord (inner ++ c :: outer)) (.request (raw k) p next) =
        through (stack coord outer)
          ((c.arm p (fun a =>
            (through (stack coord inner) (next a)).mapRequests (cross path))).mapRequests (back path)) := by
  obtain ⟨l, found, cap⟩ := (hit_exact coord c k).mp chosen
  obtain ⟨path, ok, rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨path, ok, ?_⟩
  have split : stack coord (inner ++ c :: outer) =
      stack coord inner ++ ⟨path, c.key, c.arm⟩ :: stack coord outer := by
    simp [stack, Candidate.layer, ok]
  rw [split, through, List.foldl_append]
  change through (stack coord outer) (applyLayer ⟨path, c.key, c.arm⟩
    (through (stack coord inner) (.request (raw k) p next))) = _
  rw [miss coord inner k p next skipped]
  simp only [applyLayer, Computation.mapRequests, Computation.shallowHandle, ite_eq_left cap]

end Yulang.ReturnedVisibility
