import Init

/-!
A recursive callback can lose different parents at different crossings.
The operation number indexes the catalog. The denied lists, the mapping
from a parent to its operations, the identity encoding of live closures
and caller snapshots, and the order of observed frames are VM inputs.
Closures are identified by allocation, never by a code tag or register.

Separate checks cover Closure::installation, Call::installed, and the
mutable installation list at a hidden Invoke. The latter determines
whether the handlers between calls are visible at this crossing. The
choice of which crossings to perform and handler dispatch are separate.
-/
namespace Yulang.CallbackDenial

/-- A newly allocated closure, denied operations, and optional tail stamp.
Follow previous links from the newest allocation to the oldest. -/
abbrev Step := Nat × List Nat × Option Nat
abbrev Token := Nat × Option Nat

def token (s : Step) : Token := (s.1, s.2.2)

def current (root : Nat) (history : List Step) : Token :=
  (history.head?.map token).getD (root, none)

def denies (op : Nat) (s : Step) : Bool := s.2.1.contains op

/-- The VM replaces the candidate even when it has seen a denial already. -/
def scan (op : Nat) (history : List Step) (initial : Token) : Token :=
  history.foldl (fun atStep s => if denies op s then token s else atStep) initial

def installation (root : Nat) (history : List Step) (op : Nat) : Token :=
  scan op history (current root history)

/-- Validate binary-search keys and distinguish all live allocations. -/
def valid (root : Nat) (history : List Step) : Bool :=
  decide (root :: history.map Prod.fst).Nodup &&
  history.all (fun s => decide (s.2.1.Pairwise (· < ·)))

def check (root : Nat) (history : List Step) (operation chosen : Nat) : Bool :=
  valid root history &&
  (installation root history operation).1 == chosen

def first (op : Nat) (history : List Step) : Option Step :=
  history.reverse.find? (denies op)

theorem first_iff (op : Nat) (history : List Step) (s : Step) :
    first op history = some s ↔ op ∈ s.2.1 ∧
      ∃ earlier later, history.reverse = earlier ++ s :: later ∧
        ∀ a ∈ earlier, op ∉ a.2.1 := by
  simp [first, List.find?_eq_some_iff_append, denies]

theorem first_none (op : Nat) (history : List Step) :
    first op history = none ↔ ∀ a ∈ history, op ∉ a.2.1 := by
  simp [first, List.find?_eq_none, denies]

theorem first_cons (op : Nat) (s : Step) (history : List Step) :
    first op (s :: history) =
      (first op history).or (if denies op s then some s else none) := by
  simp [first, List.find?_append, List.find?_cons]
  cases denies op s <;> rfl

theorem scan_exact (op : Nat) (history : List Step) (initial : Token) :
    scan op history initial = ((first op history).map token).getD initial := by
  induction history generalizing initial with
  | nil => rfl
  | cons s history ih =>
    rw [first_cons, scan, List.foldl_cons, ← scan, ih]
    cases first op history <;> cases h : denies op s <;> rfl

theorem check_iff (root : Nat) (history : List Step) (op chosen : Nat) :
    check root history op chosen = true ↔
      (root :: history.map Prod.fst).Nodup ∧
      (∀ s ∈ history, s.2.1.Pairwise (· < ·)) ∧
      chosen = (((first op history).map token).getD (current root history)).1 := by
  rw [eq_comm (a := chosen)]
  simp [check, valid, installation, scan_exact, List.all_eq_true, and_assoc]

/-- A transfer at the front is a later event. It cannot move a window
already selected by an older denial. -/
theorem stable (root op : Nat) (later history : List Step) (s : Step)
    (hit : first op history = some s) :
    installation root (later ++ history) op = token s := by
  rw [installation, scan_exact, first, List.reverse_append, List.find?_append]
  unfold first at hit
  rw [hit]
  rfl

/-- A source slot may be read by many destinations in one parallel copy.
Follow any one such ancestry, retaining the complete sequence of grants
as well as the compressed history. A no-change transfer may be omitted
when it loses no permission that had survived the earlier grants. This
side condition is for an initially permitted operation. -/
inductive Track (op : Nat) : List Step → List Step → Prop where
  | start : Track op [] []
  | change {all kept} (s : Step) : Track op all kept → Track op (s :: all) (s :: kept)
  | same {all kept} (s : Step) : Track op all kept →
      ((∀ a ∈ all, op ∉ a.2.1) → op ∉ s.2.1) → Track op (s :: all) kept

theorem Track.exact {op : Nat} {all kept : List Step} (trace : Track op all kept) :
    first op kept = first op all := by
  induction trace with
  | start => rfl
  | change s _ ih => rw [first_cons, first_cons op s, ih]
  | @same all _ s _ unchanged ih =>
    rw [ih, first_cons]
    cases h : first op all with
    | some => rfl
    | none => simp [denies, unchanged ((first_none op all).mp h)]

theorem tracked_installation {op : Nat} {all kept : List Step} (trace : Track op all kept)
    (root : Nat) :
    installation root kept op = ((first op all).map token).getD (current root kept) := by
  rw [installation, scan_exact, trace.exact]

/-- For a table whose tag determines its permission, the intersection
law alone justifies omitting links on unchanged tags. The invariant
starts with the empty history for every initially allowed operation. -/
theorem narrow {op : Nat} {all kept : List Step} (trace : Track op all kept)
    (permit : Nat → Bool) (src dst : Nat) (s : Step)
    (old : permit src = true ↔ ∀ a ∈ all, op ∉ a.2.1)
    (meet : permit dst = true ↔ permit src = true ∧ op ∉ s.2.1) :
    (permit dst = true ↔ ∀ a ∈ s :: all, op ∉ a.2.1) ∧
      Track op (s :: all) (if src = dst then kept else s :: kept) := by
  constructor
  · rw [meet, old, List.forall_mem_cons, and_comm]
  · by_cases eq : src = dst
    · rw [ite_eq_left eq]
      exact .same s trace (fun h => (meet.mp (eq ▸ old.mpr h)).2)
    · rw [ite_eq_right eq]
      exact .change s trace

/-- A parallel assignment reads every source in the same old table.
There is no injectivity or acyclicity assumption on the source map. -/
def advance (history : List Step) (move : Option (Step × Bool)) (compress : Bool) :
    List Step :=
  match move with
  | none => history
  | some (s, changed) => if compress && !changed then history else s :: history

theorem parallel {op : Nat} {all kept : Nat → List Step}
    (before : ∀ src, Track op (all src) (kept src))
    (src : Nat → Nat) (move : Nat → Option (Step × Bool))
    (unchanged : ∀ dst s, move dst = some (s, false) →
      (∀ a ∈ all (src dst), op ∉ a.2.1) → op ∉ s.2.1) (dst : Nat) :
    Track op (advance (all (src dst)) (move dst) false)
      (advance (kept (src dst)) (move dst) true) := by
  cases h : move dst with
  | none => exact before _
  | some r =>
    obtain ⟨s, changed⟩ := r
    cases changed with
    | false => exact .same s (before _) (unchanged dst s h)
    | true => exact .change s (before _)

/-- The closure IDs read at the from and to slots are projections of
the same saved caller. Slots with no saved closure contribute nothing. -/
abbrev Window := Nat × List Nat × List Nat

def installed (v : Token) (w : Window) : Bool :=
  match v.2 with
  | some stamp => stamp == w.1
  | none => w.2.1.contains v.1 && !w.2.2.contains v.1

def checkCall (value : Nat) (tail : Option Nat) (saved : Nat)
    (fromIds toIds : List Nat) (found : Bool) : Bool :=
  installed (value, tail) (saved, fromIds, toIds) == found

def Matches (v : Token) (w : Window) : Prop :=
  v.2 = some w.1 ∨ (v.2 = none ∧ v.1 ∈ w.2.1 ∧ v.1 ∉ w.2.2)

theorem installed_iff (v : Token) (w : Window) : installed v w = true ↔ Matches v w := by
  cases h : v.2 <;> simp [Matches, installed, h]

theorem checkCall_iff (value : Nat) (tail : Option Nat) (saved : Nat)
    (fromIds toIds : List Nat) (found : Bool) :
    checkCall value tail saved fromIds toIds found = true ↔
      (found = true ↔ Matches (value, tail) (saved, fromIds, toIds)) := by
  rw [checkCall, beq_iff_eq, eq_comm, Bool.eq_iff_iff, installed_iff]

/-- none denotes an installation whose window was crossed already. -/
abbrev Installation := Nat × Option Token

def opens (owner : Nat) (window : Option Window) (entry : Installation) : Bool :=
  match window with
  | none => false
  | some w => owner == entry.1 && entry.2.all (fun v => installed v w)

def Eligible (owner : Nat) (window : Option Window) (entry : Installation) : Prop :=
  owner = entry.1 ∧ ∃ w, window = some w ∧ ∀ v, entry.2 = some v → Matches v w

theorem opens_iff (owner : Nat) (window : Option Window) (entry : Installation) :
    opens owner window entry = true ↔ Eligible owner window entry := by
  cases window <;> cases h : entry.2 <;> simp [opens, Eligible, h, installed_iff]

/-- The mutable any loop stops at its first successful entry. -/
def cross (owner : Nat) (window : Option Window) :
    List Installation → Bool × List Installation
  | [] => (false, [])
  | e :: es =>
    if opens owner window e then (true, (e.1, none) :: es)
    else
      let rest := cross owner window es
      (rest.1, e :: rest.2)

def checkCross (before : List Installation) (owner : Nat) (window : Option Window)
    (visible : Bool) (after : List Installation) : Bool :=
  cross owner window before == (visible, after)

theorem checkCross_iff (before : List Installation) (owner : Nat) (window : Option Window)
    (visible : Bool) (after : List Installation) :
    checkCross before owner window visible after = true ↔
      (cross owner window before).1 = visible ∧ (cross owner window before).2 = after := by
  rw [checkCross, beq_iff_eq, Prod.ext_iff]

theorem cross_iff (owner : Nat) (window : Option Window) (before : List Installation) :
    (cross owner window before).1 = true ↔ ∃ e ∈ before, Eligible owner window e := by
  induction before with
  | nil => simp [cross]
  | cons e es ih =>
    by_cases h : opens owner window e = true
    · simp [cross, h, (opens_iff _ _ _).mp h]
    · simp [cross, h, ih, mt (opens_iff _ _ _).mpr h]

theorem no_window (owner : Nat) (before : List Installation) :
    cross owner none before = (false, before) := by
  induction before <;> simp_all [cross, opens]

theorem missed {owner : Nat} {window : Option Window} {before : List Installation}
    (h : (cross owner window before).1 = false) :
    (cross owner window before).2 = before := by
  induction before with
  | nil => rfl
  | cons e es ih =>
    by_cases hit : opens owner window e = true
    · simp [cross, hit] at h
    · simp [cross, hit] at h ⊢
      exact ih h

theorem crossed {owner : Nat} {window : Option Window} {before : List Installation}
    (h : (cross owner window before).1 = true) :
    ∃ left e right, before = left ++ e :: right ∧
      (cross owner window before).2 = left ++ (owner, none) :: right ∧
      Eligible owner window e ∧ ∀ x ∈ left, ¬Eligible owner window x := by
  induction before with
  | nil => contradiction
  | cons e es ih =>
    by_cases hit : opens owner window e = true
    · have yes := (opens_iff _ _ _).mp hit
      refine ⟨[], e, es, rfl, ?_, yes, by simp⟩
      rw [cross, ite_eq_left hit]
      simp [yes.1]
    · simp [cross, hit] at h
      obtain ⟨l, x, r, old, new, ok, no⟩ := ih h
      refine ⟨e :: l, x, r, by rw [old]; rfl, ?_, ok, ?_⟩
      · simp [cross, hit, new]
      · intro y mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact mt (opens_iff _ _ _).mpr hit
        · exact no _ mem

private theorem visible_cons (owner : Nat) (w : Option Window) (e : Installation)
    (es : List Installation) :
    (cross owner w (e :: es)).1 = true ↔
      Eligible owner w e ∨ (cross owner w es).1 = true := by
  simp [cross_iff]

/-- A successful crossing makes all later calls of the same owner with
a saved caller visible. Every other owner retains its old test, even
with duplicates and previously cleared entries. -/
theorem after_cross (owner : Nat) (w : Option Window) (before : List Installation)
    (next : Nat) (u : Window) :
    (cross next (some u) (cross owner w before).2).1 = true ↔
      (cross next (some u) before).1 = true ∨
      (next = owner ∧ (cross owner w before).1 = true) := by
  induction before with
  | nil => simp [cross]
  | cons e es ih =>
    by_cases h : opens owner w e = true
    · have eq := ((opens_iff _ _ _).mp h).1
      rw [cross.eq_2 owner w e es, ite_eq_left h]
      simp only [visible_cons, and_true]
      by_cases same : next = owner
      · simp [Eligible, same, eq]
      · have ne : next ≠ e.1 := fun he => same (he.trans eq.symm)
        simp [Eligible, ne, same]
    · rw [cross.eq_2 owner w e es, ite_eq_right h]
      simp only [visible_cons, ih, or_assoc]

abbrev Crossing := Nat × Option Window

def replay (before : List Installation) (calls : List Crossing) : List Installation :=
  calls.foldl (fun es c => (cross c.1 c.2 es).2) before

/-- Each call can be tested against the initial immutable list. Once
any matching window has been reached, later crossings of the same
owner with saved callers stay visible. -/
theorem replay_iff (before : List Installation) (calls : List Crossing)
    (owner : Nat) (w : Window) :
    (cross owner (some w) (replay before calls)).1 = true ↔
      ∃ c ∈ (owner, some w) :: calls, c.1 = owner ∧ (cross c.1 c.2 before).1 = true := by
  rw [← List.reverse_reverse calls]
  generalize calls.reverse = rev
  induction rev generalizing w with
  | nil => simp [replay]
  | cons c cs ih =>
    rw [List.reverse_cons, replay, List.foldl_append, List.foldl_cons, List.foldl_nil, ← replay,
      after_cross, ih]
    by_cases same : c.1 = owner
    · cases hw : c.2 with
      | none => simp [same, hw, no_window]
      | some u =>
        rw [same, ih]
        simp [same, hw, or_assoc, or_left_comm, or_comm]
    · simp [same, Ne.symm same]

/-- The owner's closure allocation with no previous link and the
subsequent transfer history. Sources follow the send's slot order. -/
abbrev Source := Nat × Nat × List Step

def request (op : Nat) (sources : List Source) : List Installation :=
  sources.map fun s => (s.1, some (installation s.2.1 s.2.2 op))

def checkRequest (operation : Nat) (sources : List Source)
    (actual : List Installation) : Bool :=
  sources.all (fun s => valid s.2.1 s.2.2) && request operation sources == actual

theorem request_exact {op : Nat} {sources : List Source} {actual : List Installation}
    (ok : checkRequest op sources actual = true) :
    actual = request op sources := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2).symm

def selected (op root : Nat) (history : List Step) : Token :=
  ((first op history).map token).getD (current root history)

theorem eligible_iff (op owner : Nat) (window : Option Window) (sources : List Source) :
    (cross owner window (request op sources)).1 = true ↔
      ∃ root history w, (owner, root, history) ∈ sources ∧ window = some w ∧
        Matches (selected op root history) w := by
  rw [cross_iff]
  constructor
  · rintro ⟨e, mem, eq, w, hw, h⟩
    obtain ⟨⟨i, root, history⟩, source, rfl⟩ := List.mem_map.mp mem
    change owner = i at eq
    subst i
    refine ⟨root, history, w, source, hw, ?_⟩
    simpa only [installation, scan_exact, selected] using h _ rfl
  · rintro ⟨root, history, w, source, hw, h⟩
    refine ⟨_, List.mem_map.mpr ⟨(owner, root, history), source, rfl⟩, rfl, w, hw, ?_⟩
    intro v hv
    cases hv
    simpa only [installation, scan_exact, selected] using h

/-- At a hidden Invoke with a saved caller, the between-handlers become
visible exactly when this or a previous window of that owner matches
an initial installation. Windows are examined in request order, whereas
each closure's first denial is selected in transfer order. -/
theorem visible_iff {op owner : Nat} {sources : List Source} {actual after : List Installation}
    {visible : Bool} {w : Window} (start : checkRequest op sources actual = true)
    (prior : List Crossing)
    (ok : checkCross (replay actual prior) owner (some w) visible after = true) :
    visible = true ↔
      ∃ root history u, (owner, root, history) ∈ sources ∧
        (owner, some u) ∈ (owner, some w) :: prior ∧
        Matches (selected op root history) u := by
  rw [← ((checkCross_iff ..).mp ok).1, request_exact start, replay_iff]
  constructor
  · rintro ⟨⟨i, win⟩, mem, rfl, hit⟩
    obtain ⟨r, h, u, src, eq, found⟩ := (eligible_iff ..).mp hit
    exact ⟨r, h, u, src, eq ▸ mem, found⟩
  · rintro ⟨r, h, u, src, mem, found⟩
    exact ⟨(owner, some u), mem, rfl, (eligible_iff ..).mpr ⟨r, h, u, src, rfl, found⟩⟩

/-! The parent-indexed representation stores a permission on the link.
A single send has one parent, shared by all its installations. -/

abbrev Grant := Option (List Nat)
abbrev GrantStep := Nat × Grant × Option Nat
abbrev GrantSource := Nat × Nat × List GrantStep

/-- Glob is none. Hidden and Only [] both allow no parents. -/
def allows (parent : Nat) (grant : Grant) : Bool :=
  grant.all fun keys => keys.contains parent

def project (parent : Nat) (s : GrantStep) : Step :=
  (s.1, if allows parent s.2.1 then [] else [parent], s.2.2)

def checkGrant (root : Nat) (history : List GrantStep) (parent chosen : Nat) : Bool :=
  check root (history.map (project parent)) parent chosen

def projectSource (parent : Nat) (s : GrantSource) : Source :=
  (s.1, s.2.1, s.2.2.map (project parent))

def checkGrantRequest (parent : Nat) (sources : List GrantSource)
    (actual : List Installation) : Bool :=
  checkRequest parent (sources.map (projectSource parent)) actual

def firstGrantDenial (parent : Nat) (history : List GrantStep) : Option GrantStep :=
  history.reverse.find? fun s => !allows parent s.2.1

theorem grant_first_iff (parent : Nat) (history : List GrantStep) (s : GrantStep) :
    firstGrantDenial parent history = some s ↔ allows parent s.2.1 = false ∧
      ∃ earlier later, history.reverse = earlier ++ s :: later ∧
        ∀ a ∈ earlier, allows parent a.2.1 = true := by
  simp [firstGrantDenial, List.find?_eq_some_iff_append]

theorem grant_none_iff (parent : Nat) (history : List GrantStep) :
    firstGrantDenial parent history = none ↔ ∀ a ∈ history, allows parent a.2.1 = true := by
  simp [firstGrantDenial, List.find?_eq_none]

def grantToken (s : GrantStep) : Token := (s.1, s.2.2)

def grantSelection (parent root : Nat) (history : List GrantStep) : Token :=
  ((firstGrantDenial parent history).map grantToken).getD
    ((history.head?.map grantToken).getD (root, none))

theorem project_exact (parent root : Nat) (history : List GrantStep) :
    selected parent root (history.map (project parent)) = grantSelection parent root history := by
  have test : denies parent ∘ project parent = fun s => !allows parent s.2.1 := by
    funext s
    cases h : allows parent s.2.1 <;> simp [Function.comp, denies, project, h]
  rw [selected, first, ← List.map_reverse, List.find?_map, test, current, List.head?_map,
    Option.map_map, Option.map_map]
  rfl

theorem checkGrant_exact {root parent chosen : Nat} {history : List GrantStep}
    (ok : checkGrant root history parent chosen = true) :
    chosen = (grantSelection parent root history).1 := by
  rw [← project_exact]
  exact ((check_iff ..).mp ok).2.2

theorem grant_visible_iff {parent owner : Nat} {sources : List GrantSource}
    {actual after : List Installation} {visible : Bool} {w : Window}
    (start : checkGrantRequest parent sources actual = true) (prior : List Crossing)
    (ok : checkCross (replay actual prior) owner (some w) visible after = true) :
    visible = true ↔
      ∃ root history u, (owner, root, history) ∈ sources ∧
        (owner, some u) ∈ (owner, some w) :: prior ∧
        Matches (grantSelection parent root history) u := by
  rw [checkGrantRequest] at start
  rw [visible_iff start prior ok]
  constructor
  · rintro ⟨root, h, u, src, mem, hit⟩
    obtain ⟨⟨i, r, history⟩, old, eq⟩ := List.mem_map.mp src
    simp [projectSource] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact ⟨r, history, u, old, mem, by rwa [← project_exact]⟩
  · rintro ⟨root, h, u, src, mem, hit⟩
    refine ⟨root, h.map (project parent), u,
      List.mem_map.mpr ⟨(owner, root, h), src, rfl⟩, mem, ?_⟩
    rwa [project_exact]

end Yulang.CallbackDenial
