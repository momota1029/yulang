import Yulang.ReceiverCone

/-!
# One ordered pass over scalar element requests

Fix the predecessor graph, the input set computed at the start of the
pass, annotation and division flags, and the missing-method predicate.
A successful Range traversal writes Int to the local lower bound of its
item. It does not change any of those fixed inputs. The static summary
contains the initial join and two existential tests. Each source needs
only one additional monotone bit during this pass.

The concrete writes still take place, including at unannotated items,
because subsequent passes can observe them. No upper bounds are used.
-/
namespace Yulang.UnifiedInference.ElementsWave

open SccProjection
open SccProjection.Region (Lower visit)
open AssociatedBounds (atom)
open AssociatedBounds.OutputShare (Frontier)
open ReceiverCone (scan scan_tags)

abbrev Lowers := Nat → Lower

def supply (live : Lowers) (item j : Nat) : Lower :=
  if j = item then (live j).join (atom .int) else live j

def overlay (start : Lower) (bit : Bool) :=
  if bit then start.join (atom .int) else start

private theorem written_tags (start : Lowers) (items : List Nat) (i : Nat) (t : Lower.Tag) :
    (items.foldl supply start i).Has t ↔
      (start i).Has t ∨ i ∈ items ∧ (atom .int).Has t := by
  induction items generalizing start with
  | nil => simp
  | cons j items ih =>
    rw [List.foldl_cons, ih, supply]
    by_cases eq : i = j <;> simp [eq, Lower.has_join, or_assoc] <;> grind

/-- The exact tags of a fresh scan after any finite list of Int supplies.
Neither the scan nor the writes must be duplicate free. -/
theorem scan_written_tags (start : Lowers) (items xs : List Nat) (t : Lower.Tag) :
    (scan (items.foldl supply start) xs).Has t ↔
      (scan start xs).Has t ∨ (∃ i ∈ items, i ∈ xs) ∧ (atom .int).Has t := by
  simp only [scan_tags, written_tags]
  constructor
  · rintro ⟨i,hi,(old | ⟨hit,int⟩)⟩
    · exact .inl ⟨i,hi,old⟩
    · exact .inr ⟨⟨i,hit,hi⟩,int⟩
  · rintro (⟨i,hi,old⟩ | ⟨⟨i,hit,hi⟩,int⟩)
    · exact ⟨i,hi,.inl old⟩
    · exact ⟨i,hi,.inr ⟨hit,int⟩⟩

private theorem normal_scan (start : Lowers) (xs : List Nat) : (scan start xs).Normal := by
  simpa only [scan, List.foldl_map] using (ReceiverCone.folded (xs.map start)).1

/-- Equality includes the stored canonical mask, even for noncanonical
initial lowers. The bit records whether a written item was reachable. -/
theorem overlay_exact (start : Lowers) (items xs : List Nat) (bit : Bool)
    (hit : bit = true ↔ ∃ i ∈ items, i ∈ xs) :
    overlay (scan start xs) bit = scan (items.foldl supply start) xs := by
  apply Lower.equal _ (normal_scan ..)
  · intro t
    rw [scan_written_tags, ← hit]
    cases bit <;> simp [overlay, Lower.has_join]
  · unfold overlay
    split
    · exact Lower.normal_join ..
    · exact normal_scan ..

structure Wave where
  graph : Graph
  lower : Lowers
  input : Nat → Bool
  annotated : Nat → Bool
  dividing : Nat → Bool
  missing : Nat → Bool

def Wave.waiting (w : Wave) (i : Nat) :=
  (w.input i || w.dividing i) && !w.annotated i

structure Facts where
  lower : Lower
  pending : Bool
  missing : Bool
  deriving DecidableEq, Repr

def summary (w : Wave) (live : Lowers) (s : Nat) : Facts :=
  let xs := visit w.graph s
  ⟨scan live xs, xs.any w.waiting, xs.any w.missing⟩

def initial (w : Wave) (s : Nat) := summary w w.lower s

/-- One static table can serve both requests with a declaration and
requests that check for a missing product method. -/
inductive Answer where
  | missing
  | pending
  | closed (bound : Lower)
  deriving DecidableEq, Repr

def observe (facts : Facts) (check bit : Bool) : Answer :=
  if check && facts.missing then .missing
  else if facts.pending then .pending
  else .closed (overlay facts.lower bit)

variable {w : Wave} {s i : Nat}

theorem pending_answer (hp : (initial w s).pending = true)
    (live : Lowers) (check bit : Bool) :
    observe (summary w live s) check bit =
      if check && (initial w s).missing then .missing else .pending := by
  rw [observe, show (summary w live s).pending = true from hp, ite_eq_left rfl]
  rfl

/-- Every request item was included in element_inputs before this pass. -/
theorem pending_of_unannotated (ok : Bounded w.graph) (inside : s < w.graph.size)
    (path : Path w.graph s i) (item : w.input i = true) (raw : w.annotated i = false) :
    (initial w s).pending = true := by
  exact List.any_eq_true.mpr ⟨i, ((Region.correct ok inside).exact i).mpr path,
    by simp [Wave.waiting, item, raw]⟩

/-- The dynamic bit tracks only annotated writes. -/
def Marks (w : Wave) (items : List Nat) (bits : Seen) : Prop :=
  ∀ s, s ∈ bits ↔ ∃ i ∈ items, w.annotated i = true ∧ Path w.graph s i

variable {items : List Nat} {bits : Seen}

theorem Marks.closed_hit (h : Marks w items bits) (ok : Bounded w.graph)
    (inside : s < w.graph.size) (inputs : ∀ i ∈ items, w.input i = true)
    (closed : (initial w s).pending = false) :
    bits.contains s = true ↔ ∃ i ∈ items, i ∈ visit w.graph s := by
  rw [Std.HashSet.contains_iff_mem,h s]
  simp only [(Region.correct ok inside).exact]
  constructor
  · rintro ⟨i,hi,_,path⟩
    exact ⟨i,hi,path⟩
  · rintro ⟨i,hi,path⟩
    refine ⟨i,hi,?_,path⟩
    cases e : w.annotated i with
    | true => rfl
    | false =>
      have pending := pending_of_unannotated ok inside path (inputs i hi) e
      simp [closed] at pending

theorem Marks.observe_exact (h : Marks w items bits) (ok : Bounded w.graph)
    (inside : s < w.graph.size) (inputs : ∀ i ∈ items, w.input i = true) (check : Bool) :
    observe (initial w s) check (bits.contains s) =
      observe (summary w (items.foldl supply w.lower) s) check false := by
  cases hp : (initial w s).pending with
  | true =>
    exact (pending_answer hp w.lower check _).trans (pending_answer hp _ check false).symm
  | false =>
    have eq := overlay_exact w.lower items _ _ (h.closed_hit ok inside inputs hp)
    simp only [initial, summary] at hp
    simp only [initial, summary, observe, hp, Bool.false_eq_true, ↓reduceIte, eq,
      show ∀ x, overlay x false = x from fun _ => rfl]

/-! The static join and both flags use the same completed cones. -/
def prepare (w : Wave) (fresh exits : List Nat) (saved : Nat → Facts) : Facts :=
  ⟨ReceiverCone.reuse w.lower (fun r => (saved r).lower) fresh exits,
    exits.any (fun r => (saved r).pending) || fresh.any w.waiting,
    exits.any (fun r => (saved r).missing) || fresh.any w.missing⟩

theorem prepare_exact {fresh exits : List Nat} {saved : Nat → Facts}
    (ok : Bounded w.graph) (inside : s < w.graph.size)
    (front : Frontier w.graph s fresh exits)
    (cache : ∀ r ∈ exits, saved r = initial w r) :
    prepare w fresh exits saved = initial w s := by
  have lower : ReceiverCone.reuse w.lower (fun r => (saved r).lower) fresh exits =
      (initial w s).lower :=
    ReceiverCone.receiver_bound (fun r hr => by rw [cache r hr]; rfl) front ok inside
  have flags (test prior : Nat → Bool)
      (agree : ∀ r ∈ exits, prior r = (visit w.graph r).any test) :
      (exits.any prior || fresh.any test) = (visit w.graph s).any test := by
    apply Bool.eq_iff_iff.mpr
    rw [AssociatedBounds.OutputShare.reuse_any front ok inside test prior
      (fun r hr => by rw [agree r hr, List.any_eq_true]), List.any_eq_true]
    simp only [(Region.correct ok inside).exact]
  rw [prepare, lower,
    flags w.waiting (fun r => (saved r).pending) (fun r hr => by rw [cache r hr]; rfl),
    flags w.missing (fun r => (saved r).missing) (fun r hr => by rw [cache r hr]; rfl)]
  rfl

/-! Mark all receivers that depend on a newly supplied item. An
implementation may stop at an already marked vertex, since every receiver
upstream of that vertex was also marked. -/
def Closed (g : Graph) (bits : Seen) : Prop :=
  ∀ s i, Path g s i → i ∈ bits → s ∈ bits

theorem Marks.closed (h : Marks w items bits) : Closed w.graph bits := by
  intro s i path hit
  obtain ⟨j,hj,ann,reach⟩ := (h i).mp hit
  exact (h s).mpr ⟨j,hj,ann,path.trans reach⟩

abbrev Push := Seen → Nat → Seen

def Propagates (g : Graph) (push : Push) : Prop :=
  ∀ bits, Closed g bits → ∀ i, i < g.size → ∀ s,
    s ∈ push bits i ↔ s ∈ bits ∨ Path g s i

variable {g : Graph} {push : Push}

private theorem rev_ok (ok : Bounded g) : Bounded (Components.transpose g) := by
  intro a b edge
  simp only [Components.transpose, Components.size_scatter]
  exact source_lt ((Components.transpose_edge ok).mp edge)

def reversePush (g : Graph) : Push :=
  let rev := Components.transpose g
  fun bits i => bits.insertMany (visit rev i)

theorem reversePush_exact (ok : Bounded g) : Propagates g (reversePush g) := by
  intro bits _ i inside s
  have hi : i < (Components.transpose g).size := by simpa [Components.transpose]
  simp only [reversePush, Std.HashSet.mem_insertMany_list, List.contains_iff_mem,
    (Region.correct (rev_ok ok) hi).exact, Components.transpose_path ok]

/-- Stop at the first marked vertices in the reverse traversal. Only
fresh vertices have to be inserted, including in the presence of cycles. -/
theorem stopped_push {fresh exits : List Nat}
    (ok : Bounded g) (inside : i < g.size) (closed : Closed g bits)
    (front : Frontier (Components.transpose g) i fresh exits)
    (known : ∀ r ∈ exits, r ∈ bits) :
    ∀ s, s ∈ bits.insertMany fresh ↔ s ∈ bits ∨ Path g s i := by
  have hi : i < (Components.transpose g).size := by simpa [Components.transpose]

  intro s
  rw [← reversePush_exact ok bits closed i inside s]
  simp only [reversePush, Std.HashSet.mem_insertMany_list, List.contains_iff_mem,
    ← front.cover (rev_ok ok) hi, List.mem_append, List.mem_flatMap]
  constructor
  · exact fun hit => hit.imp_right Or.inr
  · rintro (old | (⟨r,hr,path⟩ | localHit))
    · exact .inl old
    · have hr' := (front.cachedPath r hr).lt (rev_ok ok) hi
      have path' := ((Region.correct (rev_ok ok) hr').exact s).mp path
      exact .inl (closed s r ((Components.transpose_path ok).mp path') (known r hr))
    · exact .inr localHit

def advance (w : Wave) (push : Push) (bits : Seen) (i : Nat) : Seen :=
  if w.annotated i && !bits.contains i then push bits i else bits

theorem advance_iff (prop : Propagates w.graph push) (closed : Closed w.graph bits)
    (inside : i < w.graph.size) (s : Nat) :
    s ∈ advance w push bits i ↔ s ∈ bits ∨ w.annotated i = true ∧ Path w.graph s i := by
  by_cases old : i ∈ bits
  · simp [advance, old]
    exact fun _ path => closed s i path old
  · cases ann : w.annotated i <;> simp [advance, ann, old, prop bits closed i inside]

theorem advance_mono (prop : Propagates w.graph push) (closed : Closed w.graph bits)
    (inside : i < w.graph.size) : ∀ s ∈ bits, s ∈ advance w push bits i :=
  fun _ old => (advance_iff prop closed inside _).mpr (.inl old)

theorem Marks.advance (h : Marks w items bits) (prop : Propagates w.graph push)
    (inside : i < w.graph.size) :
    Marks w (items ++ [i]) (ElementsWave.advance w push bits i) := by
  intro s
  rw [advance_iff prop h.closed inside, h s]
  simp [or_and_right, exists_or]

/-! The initial shape checks precede this loop. Each remaining site
retains its own check flag, keyed receiver test and item shape guard.
A trace records each answer and decision, including the first failure.
A keep decision means that the request is retained for the next pass. -/
structure Site where
  source : Nat
  item : Nat
  check : Bool
  keyed : Bool
  fixed : Lower → Bool
  structured : Bool

def Site.Valid (w : Wave) (q : Site) :=
  q.source < w.graph.size ∧ q.item < w.graph.size ∧ w.input q.item = true

inductive Action where
  | keep
  | supplyInt
  | reject
  | shapeFailure
  deriving DecidableEq, Repr

def range : Lower := ⟨0,false,true⟩

def choose (q : Site) : Answer → Action
  | .missing => .reject
  | .pending => .keep
  | .closed l =>
    let str := l.scalars.getLsbD 2
    if q.keyed then
      if l ≠ Lower.empty ∧ !str ∧ !q.fixed l then .reject else .keep
    else if l = range then
      if q.structured then .shapeFailure else .supplyInt
    else if l ≠ Lower.empty ∧ !l.range ∧ !str then .reject else .keep

abbrev Decisions := List (Answer × Action)

def run {σ : Type} (read : σ → Site → Answer) (write : σ → Nat → σ) :
    σ → List Site → Decisions × σ
  | state, [] => ([],state)
  | state, q :: qs =>
    let answer := read state q
    let action := choose q answer
    let rest := match action with
      | .keep => run read write state qs
      | .supplyInt => run read write (write state q.item) qs
      | .reject | .shapeFailure => ([],state)
    ((answer,action) :: rest.1,rest.2)

def linearRead (w : Wave) (live : Lowers) (q : Site) : Answer :=
  observe (summary w live q.source) q.check false

def cachedRead (table : Nat → Facts) (state : Lowers × Seen) (q : Site) : Answer :=
  observe (table q.source) q.check (state.2.contains q.source)

def update (w : Wave) (push : Push) (state : Lowers × Seen) (i : Nat) : Lowers × Seen :=
  (supply state.1 i, advance w push state.2 i)

def Correspond (w : Wave) (live : Lowers) (bits : Seen) : Prop :=
  ∃ items : List Nat, live = items.foldl supply w.lower ∧
    (∀ i ∈ items, w.input i = true) ∧ Marks w items bits

variable {live : Lowers} {table : Nat → Facts}

theorem Correspond.start (w : Wave) : Correspond w w.lower ∅ := by
  refine ⟨[],rfl,by simp,?_⟩
  simp [Marks]

theorem Correspond.write (h : Correspond w live bits) (prop : Propagates w.graph push)
    (inside : i < w.graph.size) (item : w.input i = true) :
    Correspond w (supply live i) (advance w push bits i) := by
  obtain ⟨items,rfl,inputs,hits⟩ := h
  refine ⟨items ++ [i],by rw [List.foldl_append]; rfl,?_,hits.advance prop inside⟩
  rw [List.forall_mem_append]
  exact ⟨inputs,by simpa using item⟩

theorem Correspond.read (h : Correspond w live bits) (ok : Bounded w.graph)
    (q : Site) (inside : q.source < w.graph.size)
    (eq : table q.source = initial w q.source) :
    cachedRead table (live,bits) q = linearRead w live q := by
  obtain ⟨items,rfl,inputs,hits⟩ := h
  rw [cachedRead,eq]
  exact hits.observe_exact ok inside inputs q.check

/-- The accelerated pass reproduces the exact trace and final lower table.
Only the queried sources require a static summary. -/
theorem simulate (ok : Bounded w.graph) (prop : Propagates w.graph push)
    (h : Correspond w live bits) (qs : List Site) (valid : ∀ q ∈ qs, q.Valid w)
    (cache : ∀ q ∈ qs, table q.source = initial w q.source) :
    let out := run (cachedRead table) (update w push) (live,bits) qs
    (out.1,out.2.1) = run (linearRead w) supply live qs := by
  induction qs generalizing live bits with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨⟨inside,item,member⟩,others⟩ := List.forall_mem_cons.mp valid
    obtain ⟨eq,rest⟩ := List.forall_mem_cons.mp cache
    have read := h.read ok q inside eq
    simp only [run,read]
    cases action : choose q (linearRead w live q) with
    | reject | shapeFailure => rfl
    | keep =>
      rw [← ih h others rest]
    | supplyInt =>
      rw [← ih (h.write prop item member) others rest]
      rfl

theorem wave_exact (ok : Bounded w.graph) (prop : Propagates w.graph push)
    (qs : List Site) (valid : ∀ q ∈ qs, q.Valid w)
    (cache : ∀ q ∈ qs, table q.source = initial w q.source) :
    let out := run (cachedRead table) (update w push) (w.lower,∅) qs
    (out.1,out.2.1) = run (linearRead w) supply w.lower qs :=
  simulate ok prop (Correspond.start w) qs valid cache

/-- First assume the cone is closed. Pending information can only
change an otherwise effective action to `keep`. Missing methods take
priority even when all scalar evidence is pending. -/
def provisional (q : Site) (f : Facts) (extra : Bool) : Action :=
  if q.check && f.missing then .reject
  else choose q (.closed (overlay f.lower extra))

theorem residual (q : Site) (f : Facts) (extra : Bool) :
    choose q (observe f q.check extra) =
      if (q.check && f.missing) || provisional q f extra == .keep then
        provisional q f extra
      else if f.pending then .keep else provisional q f extra := by
  unfold observe provisional
  cases q.check && f.missing <;> cases f.pending <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.true_or, beq_iff_eq]
  all_goals first | rfl | split <;> simp_all [choose]

/-- No interface traversal and no input table are needed when all
provisional actions leave this ordered wave unchanged. -/
theorem silent (w : Wave) (qs : List Site)
    (stable : ∀ q ∈ qs, provisional q (initial w q.source) false = .keep) :
    run (linearRead w) supply w.lower qs =
      (qs.map fun q => (linearRead w w.lower q, Action.keep), w.lower) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have head : choose q (linearRead w w.lower q) = .keep := by
      change choose q (observe (initial w q.source) q.check false) = .keep
      rw [residual, stable q List.mem_cons_self]
      simp
    simp only [run, head, List.map_cons, ih (fun r h => stable r (.tail _ h))]

end Yulang.UnifiedInference.ElementsWave
