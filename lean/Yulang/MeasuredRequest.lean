import Yulang.CallbackTransferHistory
import Yulang.RequestSearch

/-!
A request searches delimiter heads in order. This specification uses
predicates for the hidden handlers, active guards, and caller windows
that would release a given owner. It does not read intermediate VM
states. Initially the release predicate compares each window against the
first denial in the source's transfer history, or against the current
closure if all its transfers allowed the parent. After crossing a matching
window, later saved callers of that owner also release it. A boundary
replaces the mask of its intervening handlers for each new activation,
including those with the same static ID as an earlier one.

The parent of the requested operation, closure and snapshot identities,
frame contents, and the order and completeness of the input observations
are supplied by the VM. Clause bodies and payload tests are separate.
-/
namespace Yulang.MeasuredRequest

open CallbackDenial (Window GrantSource Matches grantSelection cross)
open CallbackTransferHistory (Route checkPath expectedAt)
open RequestCrossing (State Frame advance)
open RequestSearch (Choice Answer)

abbrev Release := Nat → Window → Prop

def fromLinks (parent : Nat) (sources : List GrantSource) : Release :=
  fun owner w => ∃ root history, (owner, root, history) ∈ sources ∧
    Matches (grantSelection parent root history) w

def fromRoutes (parent : Nat) (sources : List (GrantSource × Route)) : Release :=
  fun owner w => ∃ root history r, ((owner, root, history),r) ∈ sources ∧
    Matches (expectedAt r.table r.hops parent root history) w

/-- The first blocking transfer is chronological. If none blocked the
request, the VM tests the current closure, including a possible tail
stamp on the latest link. -/
def FirstBlock (parent root : Nat) (links : List CallbackDenial.GrantStep) (w : Window) : Prop :=
  ((∀ s ∈ links, CallbackDenial.allows parent s.2.1 = true) ∧
    Matches ((links.head?.map CallbackDenial.grantToken).getD (root, none)) w) ∨
  ∃ blocked earlier later, links.reverse = earlier ++ blocked :: later ∧
    (∀ s ∈ earlier, CallbackDenial.allows parent s.2.1 = true) ∧
    CallbackDenial.allows parent blocked.2.1 = false ∧
    Matches (CallbackDenial.grantToken blocked) w

theorem firstBlock_iff (parent root : Nat) (links : List CallbackDenial.GrantStep) (w : Window) :
    Matches (grantSelection parent root links) w ↔ FirstBlock parent root links w := by
  rw [grantSelection]
  constructor
  · cases eq : CallbackDenial.firstGrantDenial parent links with
    | none => exact fun yes => Or.inl ⟨(CallbackDenial.grant_none_iff ..).mp eq, yes⟩
    | some s =>
      obtain ⟨no, before, after, split, live⟩ := (CallbackDenial.grant_first_iff ..).mp eq
      exact fun yes => Or.inr ⟨s, before, after, split, live, no, yes⟩
  · rintro (⟨live, yes⟩ | ⟨s, before, after, split, live, no, yes⟩)
    · rw [(CallbackDenial.grant_none_iff ..).mpr live]
      exact yes
    · rw [(CallbackDenial.grant_first_iff parent links s).mpr ⟨no, before, after, split, live⟩]
      exact yes

theorem fromLinks_iff (parent : Nat) (sources : List GrantSource) (owner : Nat) (w : Window) :
    fromLinks parent sources owner w ↔
      ∃ root history, (owner, root, history) ∈ sources ∧ FirstBlock parent root history w := by
  simp only [fromLinks, firstBlock_iff]

structure View where
  hidden : Nat → Prop
  guards : Nat → Prop
  release : Release

def init (initial guards : List Nat) (release : Release) : View :=
  ⟨fun i => i ∈ initial, fun i => i ∈ guards, release⟩

def Opens (v : View) (owner : Nat) (caller : Option Window) : Prop :=
  ∃ w, caller = some w ∧ v.release owner w

def Blocks (v : View) (scopes : List Nat) : Prop :=
  (∀ id, ¬v.guards id) ∨ ∃ id ∈ scopes, v.guards id

def step (op : Nat) (v : View) (f : Frame) : View :=
  match f.mode with
  | .shallow hs .plain =>
    { v with hidden := fun i => v.hidden i ∨ (op,i) ∈ hs }
  | .shallow hs (.resume between) =>
    { v with hidden := fun i =>
        ((v.hidden i ∧ i ∉ between.map Prod.fst) ∨
          v.hidden f.owner ∧ ∃ scopes, (i,scopes) ∈ between ∧ Blocks v scopes) ∨
          (op,i) ∈ hs }
  | .shallow hs (.invoke between window ps) =>
    let opened := Opens v f.owner window
    { hidden := fun i =>
        (if i ∈ between then v.hidden f.owner ∧ ¬opened else v.hidden i) ∨ (op,i) ∈ hs
      guards := fun i => v.guards i ∨ i ∈ (ps.lookup op).getD []
      release := fun id w => v.release id w ∨ (v.hidden f.owner ∧ id = f.owner ∧ opened) }
  | _ => v

def walk (op : Nat) (v : View) (prefixFrames : List Frame) : View :=
  prefixFrames.foldl (step op) v

structure Agrees (s : State) (v : View) : Prop where
  hidden : ∀ i, i ∈ s.hidden ↔ v.hidden i
  guards : ∀ i, i ∈ s.guards ↔ v.guards i
  release : ∀ id w, (cross id (some w) s.installed).1 = true ↔ v.release id w

variable {op start parent : Nat} {s : State} {v : View} {frames : List Frame}
  {initial guards : List Nat} {sources : List GrantSource} {answer : Answer}

theorem Agrees.opens (h : Agrees s v) (owner : Nat) (caller : Option Window) :
    (cross owner caller s.installed).1 = true ↔ Opens v owner caller := by
  cases caller <;> simp [Opens, CallbackDenial.no_window, h.release]

theorem Agrees.blocks (h : Agrees s v) (scopes : List Nat) :
    RequestCrossing.Blocks s.guards scopes ↔ Blocks v scopes := by
  have empty : s.guards = [] ↔ ∀ i, ¬v.guards i := by
    simp only [← h.guards]
    cases s.guards with
    | nil => simp
    | cons a as => exact iff_of_false (by simp) (fun no => no a (by simp))
  rw [RequestCrossing.Blocks, Blocks, empty]
  simp only [h.guards, and_comm]

theorem Agrees.step (h : Agrees s v) (op : Nat) (f : Frame) :
    Agrees (advance op s f) (MeasuredRequest.step op v f) := by
  obtain ⟨owner, mode⟩ := f
  cases mode with
  | idle | active => exact h
  | shallow hs b =>
    cases b with
    | plain =>
      exact ⟨fun i => by rw [RequestCrossing.hidden]; simp [RequestCrossing.update,
        MeasuredRequest.step, h.hidden], h.guards, h.release⟩
    | resume between =>
      constructor
      · intro i
        rw [RequestCrossing.resume]
        simp only [MeasuredRequest.step, h.hidden, h.blocks]
      · intro i
        by_cases blocked : owner ∈ s.hidden <;>
          simp [advance, RequestCrossing.update, blocked, MeasuredRequest.step, h.guards]
      · intro id w
        by_cases blocked : owner ∈ s.hidden <;>
          simp [advance, RequestCrossing.update, blocked, MeasuredRequest.step, h.release]
    | invoke between window ps =>
      constructor
      · intro i
        rw [RequestCrossing.invoke, ← CallbackDenial.cross_iff, h.opens]
        simp only [MeasuredRequest.step, h.hidden]
      · intro i
        rw [RequestCrossing.invoke_guards]
        simp only [MeasuredRequest.step, h.guards]
      · intro id w
        rw [RequestCrossing.invoke_installations]
        by_cases blocked : owner ∈ s.hidden
        · rw [ite_eq_left blocked, CallbackDenial.after_cross, h.opens owner window]
          simp [MeasuredRequest.step, ← h.hidden, blocked, h.release]
        · simp [MeasuredRequest.step, ← h.hidden, blocked, h.release]

theorem Agrees.walk (h : Agrees s v) (op : Nat) (fs : List Frame) :
    Agrees (fs.foldl (advance op) s) (MeasuredRequest.walk op v fs) := by
  induction fs generalizing s v with
  | nil => exact h
  | cons f fs ih => exact ih (h.step op f)

theorem initial_agreement {installed : List CallbackDenial.Installation}
    (h : CallbackDenial.checkGrantRequest parent sources installed = true)
    (initial guards : List Nat) :
    Agrees ⟨initial, guards, installed⟩ (init initial guards (fromLinks parent sources)) := by
  refine ⟨fun _ => .rfl, fun _ => .rfl, ?_⟩
  intro id w
  have checked : CallbackDenial.checkCross installed id (some w)
      (cross id (some w) installed).1 (cross id (some w) installed).2 = true := by
    exact (CallbackDenial.checkCross_iff ..).mpr ⟨rfl,rfl⟩
  rw [CallbackDenial.grant_visible_iff h [] checked]
  simp [init, fromLinks]

/-- The start index applies only to the first active frame of a retry. -/
def cursor (start : Nat) (before : List Frame) : Nat := if before.isEmpty then start else 0

def Candidate (op start : Nat) (v : View) (f : Frame) : Prop :=
  ∃ clauses, f.mode = .active clauses ∧ ¬v.hidden f.owner ∧
    ∃ a ∈ clauses.zipIdx.drop start, a.1.1 = op

def Earliest (op start : Nat) (v : View) (f : Frame) (c : Choice) : Prop :=
  ∃ clauses, f.mode = .active clauses ∧ ¬v.hidden f.owner ∧ c.1 = f.owner ∧
    ∃ before after, clauses.zipIdx.drop start = before ++ ((op,c.2.2),c.2.1) :: after ∧
      ∀ a ∈ before, a.1.1 ≠ op

def Skipped (op start : Nat) (v : View) (fs : List Frame) : Prop :=
  ∀ before f after, fs = before ++ f :: after →
    ¬Candidate op (cursor start before) (walk op v before) f

def Winner (op start : Nat) (v : View) (fs : List Frame) (c : Choice) : Prop :=
  ∃ before f after, fs = before ++ f :: after ∧ Skipped op start v before ∧
    Earliest op (cursor start before) (walk op v before) f c

theorem Earliest.candidate {f : Frame} {c : Choice} (hit : Earliest op start v f c) :
    Candidate op start v f := by
  obtain ⟨cs, active, visible, _, pre, post, eq, _⟩ := hit
  exact ⟨cs, active, visible, ((op,c.2.2),c.2.1), by rw [eq]; simp, rfl⟩

theorem Agrees.candidate (h : Agrees s v) (op start : Nat) (f : Frame) :
    RequestSearch.Accepts op start (advance op s f) f ↔ Candidate op start v f := by
  obtain ⟨owner, mode⟩ := f
  cases mode <;> simp [RequestSearch.Accepts, Candidate, advance, h.hidden]

theorem Agrees.earliest (h : Agrees s v) (op start : Nat) (f : Frame) (c : Choice) :
    RequestSearch.First op start (advance op s f) f c ↔ Earliest op start v f c := by
  obtain ⟨owner, mode⟩ := f
  cases mode <;> simp [RequestSearch.First, Earliest, advance, h.hidden]

theorem skipped_nil : Skipped op start v [] := by
  rintro (_ | _) <;> simp

theorem skipped_cons (f : Frame) :
    Skipped op start v (f :: frames) ↔
      ¬Candidate op start v f ∧ Skipped op 0 (step op v f) frames := by
  have zero (xs : List Frame) : cursor 0 xs = 0 := by simp [cursor]
  constructor
  · intro no
    refine ⟨no [] f frames rfl, fun before g after eq => ?_⟩
    rw [zero]
    exact no (f :: before) g after (by simp [eq])
  · rintro ⟨no, rest⟩ (_ | ⟨a,before⟩) g after eq
    · cases eq; exact no
    · obtain ⟨rfl, split⟩ := List.cons.inj eq
      have h := rest before g after split
      rw [zero] at h
      exact h

theorem winner_cons (f : Frame) (c : Choice) :
    Winner op start v (f :: frames) c ↔
      Earliest op start v f c ∨ (¬Candidate op start v f ∧ Winner op 0 (step op v f) frames c) := by
  have zero (xs : List Frame) : cursor 0 xs = 0 := by simp [cursor]
  constructor
  · rintro ⟨(_ | ⟨a,before⟩), g, after, eq, no, hit⟩
    · cases eq
      exact Or.inl hit
    · obtain ⟨rfl, split⟩ := List.cons.inj eq
      obtain ⟨first, rest⟩ := (skipped_cons _).mp no
      exact Or.inr ⟨first, before, g, after, split, rest, by rw [zero]; exact hit⟩
  · rintro (hit | ⟨no,before,g,after,eq,rest,hit⟩)
    · exact ⟨[], f, frames, rfl, skipped_nil, hit⟩
    · rw [zero] at hit
      exact ⟨f :: before, g, after, by simp [eq], (skipped_cons f).mpr ⟨no,rest⟩, hit⟩

/-- Exactly the frames up to the first winner are visited. This includes
the state after each crossing, even when owners and addresses repeat. -/
def Visits (op start : Nat) (v : View) (fs : List Frame) (a : Answer) : Prop :=
  ∀ before f after, fs = before ++ f :: after →
    (Skipped op start v before ↔
      ∃ u, a.1[before.length]? = some (f.owner, u) ∧ Agrees u (step op (walk op v before) f)) ∧
    (a.1[before.length]? = none ↔ ¬Skipped op start v before)

structure Result (op start : Nat) (v : View) (fs : List Frame) (a : Answer) : Prop where
  choice : ∀ c, a.2 = some c ↔ Winner op start v fs c
  exhausted : a.2 = none ↔ Skipped op start v fs
  visits : Visits op start v fs a
  size : a.1.length ≤ fs.length

theorem search_exact (h : Agrees s v) (op start : Nat) (fs : List Frame) :
    Result op start v fs (RequestSearch.search op start s fs) := by
  induction fs generalizing start s v with
  | nil =>
    refine ⟨fun c => ?_, iff_of_true rfl skipped_nil, ?_, Nat.le_refl _⟩
    · simp [RequestSearch.search, Winner]
    · rintro (_ | _) <;> simp
  | cons f fs ih =>
    have next := h.step op f
    have here : ∃ u, some (f.owner, advance op s f) = some (f.owner, u) ∧
        Agrees u (step op v f) := ⟨_, rfl, next⟩
    rw [RequestSearch.search]
    cases found : RequestSearch.hit op start (advance op s f) f with
    | some c =>
      have yes := ((h.earliest op start f c).mp ((RequestSearch.first_iff c).mp found)).candidate
      refine ⟨fun d => ?_, ?_, ?_, by simp⟩
      · rw [winner_cons, ← h.earliest op start, ← RequestSearch.first_iff, found]
        simp [yes]
      · simp [skipped_cons, yes]
      · rintro (_ | ⟨a,before⟩) g after eq
        · cases eq
          exact ⟨iff_of_true skipped_nil here, iff_of_false (by simp) (fun n => n skipped_nil)⟩
        · obtain ⟨rfl, _⟩ := List.cons.inj eq
          simp [skipped_cons, yes]
    | none =>
      have no := mt (h.candidate op start f).mpr (RequestSearch.miss_iff.mp found)
      have tail := ih next 0
      refine ⟨fun d => ?_, ?_, ?_, Nat.succ_le_succ tail.size⟩
      · rw [winner_cons, ← h.earliest op start, ← RequestSearch.first_iff, found]
        simp [no, tail.choice]
      · simp [skipped_cons, no, tail.exhausted]
      · rintro (_ | ⟨a,before⟩) g after eq
        · cases eq
          exact ⟨iff_of_true skipped_nil here, iff_of_false (by simp) (fun n => n skipped_nil)⟩
        · obtain ⟨rfl, split⟩ := List.cons.inj eq
          simp only [skipped_cons, and_iff_right no]
          exact tail.visits before g after split

/-- An address alone cannot distinguish different recursive activations.
The visit count identifies the exact occurrence of the winning frame. -/
theorem choice_at (h : Agrees s v) (op start : Nat) (before : List Frame)
    (f : Frame) (after : List Frame) (c : Choice) :
    let a := RequestSearch.search op start s (before ++ f :: after)
    a.1.length = before.length + 1 ∧ a.2 = some c ↔
      Skipped op start v before ∧ Earliest op (cursor start before) (walk op v before) f c := by
  induction before generalizing start s v with
  | nil =>
    simp only [List.nil_append, List.length_nil, RequestSearch.search]
    cases found : RequestSearch.hit op start (advance op s f) f with
    | some d =>
      simp [-Nat.add_eq_right, -Nat.right_eq_add, skipped_nil, cursor, walk,
        ← h.earliest op start, ← RequestSearch.first_iff, found]
    | none =>
      have none : ∀ s : State, (RequestSearch.search op 0 s after).1 = [] →
          (RequestSearch.search op 0 s after).2 = none := by
        cases after <;> simp [RequestSearch.search]
      simp [-Nat.add_eq_right, -Nat.right_eq_add, skipped_nil, cursor, walk,
        ← h.earliest op start, ← RequestSearch.first_iff, found]
      intro empty
      simp [none _ empty]
  | cons g before ih =>
    simp only [List.cons_append, List.length_cons, RequestSearch.search, skipped_cons]
    cases found : RequestSearch.hit op start (advance op s g) g with
    | some d =>
      have yes := ((h.earliest op start g d).mp ((RequestSearch.first_iff d).mp found)).candidate
      simp [-Nat.add_eq_right, -Nat.right_eq_add, yes]
    | none =>
      have no := mt (h.candidate op start g).mpr (RequestSearch.miss_iff.mp found)
      simpa [no, cursor, walk] using ih (h.step op g) 0

structure Certified (op start : Nat) (v : View) (fs : List Frame) (a : Answer)
    : Prop extends Result op start v fs a where
  depth : ∀ before f after, fs = before ++ f :: after → ∀ c,
    a.1.length = before.length + 1 ∧ a.2 = some c ↔
      Skipped op start v before ∧ Earliest op (cursor start before) (walk op v before) f c

theorem certified (h : Agrees s v)
    (ok : RequestSearch.check op initial guards s start frames answer = true) :
    Certified op start v frames answer := by
  obtain ⟨_, rfl⟩ := (Bool.and_eq_true_iff.mp ok).imp_right of_decide_eq_true
  refine ⟨search_exact h op start frames, ?_⟩
  rintro pre f post rfl c
  exact choice_at h op start pre f post c

/-- Same suffix of arguments as RequestSearch.check. With no earlier
crossings the provided installations must still equal their initial list. -/
def check (parent : Nat) (sources : List GrantSource) (op : Nat)
    (initial guards : List Nat) (s : State) (start : Nat) (frames : List Frame)
    (actual : Answer) : Bool :=
  CallbackDenial.checkGrantRequest parent sources s.installed &&
  s.hidden == initial && s.guards == guards &&
  RequestSearch.check op initial guards s start frames actual

theorem check_exact (ok : check parent sources op initial guards s start frames answer = true) :
    Certified op start (init initial guards (fromLinks parent sources)) frames answer := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨installed, rfl⟩, rfl⟩, search⟩ := ok
  exact certified (initial_agreement installed s.hidden s.guards) search

/-- A clause retry can inherit earlier crossings. Supply only the heads
already traversed, excluding the current active frame. Their state is
computed here. The checker does not evaluate earlier payloads or guards. -/
def checkAfter (parent : Nat) (sources : List GrantSource) (prior : List Frame) (op : Nat)
    (initial guards : List Nat) (s : State) (start : Nat) (frames : List Frame)
    (actual : Answer) : Bool :=
  let source := CallbackDenial.request parent (sources.map (CallbackDenial.projectSource parent))
  let first : State := ⟨initial, guards, source⟩
  (start != 0 || prior.isEmpty) &&
  CallbackDenial.checkGrantRequest parent sources source &&
  decide (prior.foldl (advance op) first = s) &&
  RequestSearch.check op initial guards s start frames actual

theorem checkAfter_exact {prior : List Frame}
    (ok : checkAfter parent sources prior op initial guards s start frames answer = true) :
    Certified op start (walk op (init initial guards (fromLinks parent sources)) prior)
      frames answer := by
  simp only [checkAfter, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_, installed⟩, rfl⟩, search⟩ := ok
  exact certified ((initial_agreement installed initial guards).walk op prior) search

def routesValid (parent : Nat) (routes : List (GrantSource × Route)) : Bool :=
  routes.all fun (src, r) => checkPath r.table r.start r.tag src.2.1 parent r.hops src.2.2

theorem fromRoutes_eq {routes : List (GrantSource × Route)}
    (ok : routesValid parent routes = true) :
    fromRoutes parent routes = fromLinks parent (routes.map Prod.fst) := by
  funext owner w
  apply propext
  constructor
  · rintro ⟨root, history, r, mem, hit⟩
    refine ⟨root, history, List.mem_map.mpr ⟨_, mem, rfl⟩, ?_⟩
    rwa [← CallbackTransferHistory.measured (List.all_eq_true.mp ok _ mem)] at hit
  · rintro ⟨root, history, mem, hit⟩
    obtain ⟨⟨s, r⟩, pair, eq⟩ := List.mem_map.mp mem
    change s = (owner, root, history) at eq
    subst s
    exact ⟨root, history, r, pair, by
      rwa [← CallbackTransferHistory.measured (List.all_eq_true.mp ok _ pair)]⟩

def checkRoutes (parent : Nat) (routes : List (GrantSource × Route)) (op : Nat)
    (initial guards : List Nat) (s : State) (start : Nat) (frames : List Frame)
    (actual : Answer) : Bool :=
  routesValid parent routes &&
  check parent (routes.map Prod.fst) op initial guards s start frames actual

theorem checkRoutes_exact {routes : List (GrantSource × Route)}
    (ok : checkRoutes parent routes op initial guards s start frames answer = true) :
    Certified op start (init initial guards (fromRoutes parent routes)) frames answer := by
  obtain ⟨valid, search⟩ := Bool.and_eq_true_iff.mp ok
  rw [fromRoutes_eq valid]
  exact check_exact search

theorem routes_after_exact {routes : List (GrantSource × Route)} {prior : List Frame}
    (valid : routesValid parent routes = true)
    (ok : checkAfter parent (routes.map Prod.fst) prior op initial guards s start frames answer =
      true) :
    Certified op start (walk op (init initial guards (fromRoutes parent routes)) prior)
      frames answer := by
  rw [fromRoutes_eq valid]
  exact checkAfter_exact ok

/-- A hidden invocation with an actual saved window. No other delimiter
can release an installation, even after a previous match. -/
def Crossing (v : View) (f : Frame) (id : Nat) (w : Window) : Prop :=
  v.hidden id ∧ ∃ hs between ps, f = ⟨id, .shallow hs (.invoke between (some w) ps)⟩

theorem step_release (op : Nat) (v : View) (f : Frame) (id : Nat) (w : Window) :
    (step op v f).release id w ↔
      v.release id w ∨ ∃ u, Crossing v f id u ∧ v.release id u := by
  obtain ⟨owner, mode⟩ := f
  cases mode with
  | idle | active => simp [step, Crossing]
  | shallow hs b =>
    cases b with
    | plain | resume => simp [step, Crossing]
    | invoke between window ps =>
      cases window <;> by_cases eq : id = owner <;> simp [step, Crossing, Opens, eq, Ne.symm,
        and_assoc, and_left_comm, and_comm]

theorem retained (op : Nat) (v : View) (fs : List Frame) (id : Nat) (w : Window)
    (yes : v.release id w) : (walk op v fs).release id w := by
  induction fs generalizing v with
  | nil => exact yes
  | cons f fs ih => exact ih _ ((step_release op v f id w).mpr (Or.inl yes))

/-- The only way a different window can now release the caller is that
a preceding hidden invocation matched an original installation of that
same owner. The two windows need not use the same closure slot. -/
theorem release_iff (op : Nat) (v : View) (fs : List Frame) (id : Nat) (w : Window) :
    (walk op v fs).release id w ↔ v.release id w ∨
      ∃ before f after u, fs = before ++ f :: after ∧
        Crossing (walk op v before) f id u ∧ v.release id u := by
  constructor
  · rw [← List.reverse_reverse fs]
    generalize fs.reverse = rev
    induction rev generalizing w with
    | nil => exact Or.inl
    | cons f rev ih =>
      rw [List.reverse_cons, walk, List.foldl_append, List.foldl_cons, List.foldl_nil, ← walk,
        step_release]
      have keep {u : Window} (ok : (walk op v rev.reverse).release id u) :
          v.release id u ∨ ∃ pre g post x, rev.reverse ++ [f] = pre ++ g :: post ∧
            Crossing (walk op v pre) g id x ∧ v.release id x := by
        rcases ih _ ok with yes | ⟨pre,g,post,x,eq,act,yes⟩
        · exact Or.inl yes
        · exact Or.inr ⟨pre,g,post ++ [f],x, by simp [eq],act,yes⟩
      rintro (ok | ⟨u, act, ok⟩)
      · exact keep ok
      · right
        rcases keep ok with yes | hit
        · exact ⟨rev.reverse,f,[],u,rfl,act,yes⟩
        · exact hit
  · rintro (ok | ⟨pre,f,post,u,rfl,act,yes⟩)
    · exact retained op v fs id w ok
    rw [walk, List.foldl_append, List.foldl_cons, ← walk, ← walk]
    exact retained _ _ _ _ _ ((step_release ..).mpr <| Or.inr
      ⟨u, act, retained op v pre id u yes⟩)

end Yulang.MeasuredRequest
