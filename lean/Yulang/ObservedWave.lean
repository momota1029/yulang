import Std

/-!
# Ordered waves with cached negative observations

The state contains all semantic effects of a commit. Propagation deferred
to the start of a wave belongs to `close`. Observations must suffice for
selection, but commits can inspect any part of the current state.

A sparse scheduler may skip an entire consecutive block if every earlier
miss in the block still has the same observation at this position. The
reverse index establishing this fact is outside the model. Extra visits
are legal. Requests need not be distinct and selection need not be monotone.
-/
namespace Yulang.UnifiedInference.ObservedWave

variable {S Q O : Type}

structure Policy (S Q O : Type) where
  close : S → S
  observe : S → Q → O
  ready : Q → O → Bool
  commit : S → Q → S

variable (p : Policy S Q O)

/-- The reference order, including immediate effects on later requests. -/
def sweep (s : S) : List Q → S × List Q
  | [] => (s, [])
  | q :: qs =>
    if p.ready q (p.observe s q) then sweep (p.commit s q) qs
    else let r := sweep s qs; (r.1, q :: r.2)

/-- Stop on an empty or unproductive pass. -/
def drain (s : S) (qs : List Q) : S × List Q :=
  let r := sweep p (p.close s) qs
  if _more : 0 < r.2.length ∧ r.2.length < qs.length then drain r.1 r.2 else r
termination_by qs.length
decreasing_by exact _more.2

/-- A snapshot belongs to the point where this occurrence last failed,
which can precede subsequent changes in the same pass. -/
structure Entry where
  request : Q
  last : Option O
  failed : ∀ o, last = some o → p.ready request o = false

def start (qs : List Q) : List (Entry p) :=
  qs.map fun q => ⟨q, none, by simp⟩

variable {p}

def Stable (s : S) (e : Entry p) := e.last = some (p.observe s e.request)

def Covers (dirty : S → Entry p → Bool) :=
  ∀ s e, dirty s e = false → Stable s e

def save (s : S) (e : Entry p) (h : p.ready e.request (p.observe s e.request) = false) :
    Entry p := ⟨e.request, some (p.observe s e.request), by
      intro o eq
      cases eq
      exact h⟩

/-- The last two indices count actual tests and the subset of tests
that fail on an occurrence that had failed before. -/
inductive Pass (dirty : S → Entry p → Bool) :
    S → List (Entry p) → S → List (Entry p) → Nat → Nat → Prop
  | nil (s) : Pass dirty s [] s [] 0 0
  | skip {s t xs ys n r} (block : List (Entry p)) (ok : ∀ e ∈ block, dirty s e = false)
      (tail : Pass dirty s xs t ys n r) : Pass dirty s (block ++ xs) t (block ++ ys) n r
  | hit {s t xs ys n r} (e : Entry p) (check : dirty s e = true)
      (h : p.ready e.request (p.observe s e.request) = true)
      (tail : Pass dirty (p.commit s e.request) xs t ys n r) :
      Pass dirty s (e :: xs) t ys (n+1) r
  | miss {s t xs ys n r} (e : Entry p) (check : dirty s e = true)
      (h : p.ready e.request (p.observe s e.request) = false)
      (tail : Pass dirty s xs t ys n r) :
      Pass dirty s (e :: xs) t (save s e h :: ys) (n+1) (r + e.last.toList.length)

variable {dirty : S → Entry p → Bool} {s t : S} {xs ys : List (Entry p)} {n r : Nat}

theorem skip_block (block : List (Entry p)) (ok : ∀ e ∈ block, Stable s e) (qs : List Q) :
    sweep p s (block.map Entry.request ++ qs) =
      ((sweep p s qs).1, block.map Entry.request ++ (sweep p s qs).2) := by
  induction block with
  | nil => simp
  | cons e es ih =>
    have miss := e.failed _ (ok e (by simp))
    specialize ih fun x hx => ok x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.cons_append, sweep, miss, Bool.false_eq_true, ↓reduceIte, ih]

theorem Pass.exact (covers : Covers dirty) (w : Pass dirty s xs t ys n r) :
    sweep p s (xs.map Entry.request) = (t, ys.map Entry.request) := by
  induction w with
  | nil => rfl
  | skip block ok _ ih =>
    rw [List.map_append, skip_block block (fun e h => covers _ _ (ok e h)), ih, List.map_append]
  | hit e _ h _ ih => simp [sweep, h, ih]
  | miss e _ h _ ih => simp [sweep, h, ih, save]

/-- No block can be skipped in the initial pass. -/
theorem Pass.first (covers : Covers dirty) (w : Pass dirty s xs t ys n r)
    (fresh : ∀ e ∈ xs, e.last = none) : n = xs.length ∧ r = 0 := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | skip block ok _ ih =>
    cases block with
    | nil => exact ih fresh
    | cons e es =>
      have h := covers _ _ (ok e List.mem_cons_self)
      rw [Stable, fresh e List.mem_cons_self] at h
      cases h
  | hit e _ _ _ ih =>
    obtain ⟨a,b⟩ := ih (fun x hx => fresh x (List.mem_cons_of_mem _ hx))
    simp [a,b]
  | miss e _ _ _ ih =>
    obtain ⟨a,b⟩ := ih (fun x hx => fresh x (List.mem_cons_of_mem _ hx))
    simp [a,b,fresh e (by simp)]

/-- Every notifier admits an ordered pass. Soundness requires coverage. -/
theorem Pass.available (dirty : S → Entry p → Bool)
    (s : S) (xs : List (Entry p)) :
    ∃ t ys n r, Pass dirty s xs t ys n r := by
  induction xs generalizing s with
  | nil => exact ⟨_, _, _, _, .nil _⟩
  | cons e xs ih =>
    cases hd : dirty s e with
    | false =>
      obtain ⟨t, ys, n, r, w⟩ := ih s
      exact ⟨_, _, _, _, .skip [e] (by simpa using hd) w⟩
    | true =>
      cases h : p.ready e.request (p.observe s e.request) with
      | false =>
        obtain ⟨t, ys, n, r, w⟩ := ih s
        exact ⟨_, _, _, _, .miss e hd h w⟩
      | true =>
        obtain ⟨t, ys, n, r, w⟩ := ih (p.commit s e.request)
        exact ⟨_, _, _, _, .hit e hd h w⟩

/-- The closing operation runs once per pass, even before the initial pass. -/
inductive Run (dirty : S → Entry p → Bool) :
    S → List (Entry p) → S → List (Entry p) → Nat → Nat → Prop
  | finish {s t : S} {xs ys : List (Entry p)} {n r : Nat} (w : Pass dirty (p.close s) xs t ys n r)
      (done : ¬ (0 < ys.length ∧ ys.length < xs.length)) :
      Run dirty s xs t ys n r
  | again {s t u : S} {xs ys zs : List (Entry p)} {n r m f : Nat} (w : Pass dirty (p.close s) xs t ys n r)
      (more : 0 < ys.length ∧ ys.length < xs.length)
      (tail : Run dirty t ys u zs m f) : Run dirty s xs u zs (n+m) (r+f)

theorem Run.available (dirty : S → Entry p → Bool) (s : S) (xs : List (Entry p)) :
    ∃ t ys n r, Run dirty s xs t ys n r := by
  obtain ⟨t,ys,n,r,w⟩ := Pass.available dirty (p.close s) xs
  by_cases more : 0 < ys.length ∧ ys.length < xs.length
  · obtain ⟨u,zs,m,f,tail⟩ := Run.available dirty t ys
    exact ⟨_,_,_,_, .again w more tail⟩
  · exact ⟨_,_,_,_, .finish w more⟩
termination_by xs.length
decreasing_by exact more.2

theorem Run.exact (covers : Covers dirty) (w : Run dirty s xs t ys n r) :
    drain p s (xs.map Entry.request) = (t, ys.map Entry.request) := by
  induction w with
  | finish w done =>
    rw [drain, Pass.exact covers w]
    simp [done]
  | again w more _ ih =>
    rw [drain, Pass.exact covers w]
    simp [more, ih]

/-- The first test and eventual successful test each consume at most
one unit per occurrence. Only further unsuccessful tests cost extra. -/
def credit (xs : List (Entry p)) : Nat :=
  (xs.map fun e => if e.last.isSome then 1 else 2).sum

theorem Pass.cost (w : Pass dirty s xs t ys n r) :
    n + credit ys ≤ credit xs + r := by
  induction w with
  | nil => simp
  | skip block _ _ ih =>
    simp only [credit, List.map_append, List.sum_append] at *
    omega
  | hit e _ _ _ ih =>
    cases h : e.last <;> simp [credit, h] at ih ⊢ <;> omega
  | miss e _ _ _ ih =>
    cases h : e.last <;> simp [credit, h, save] at ih ⊢ <;> omega

theorem Run.cost (w : Run dirty s xs t ys n r) :
    n + credit ys ≤ credit xs + r := by
  induction w with
  | finish w _ => exact w.cost
  | again w _ _ ih => have := w.cost; omega

/-- Includes arbitrarily long chains in which one request succeeds per
pass. If every recheck succeeds, at most twice the original number of
tests is needed. No cost for maintaining the index is claimed here. -/
theorem ordered (covers : Covers dirty) {qs : List Q} (w : Run dirty s (start p qs) t ys n r) :
    drain p s qs = (t, ys.map Entry.request) ∧ n ≤ 2 * qs.length + r := by
  constructor
  · simpa [start, Function.comp_def] using Run.exact covers w
  · have h : credit (start p qs) = 2 * qs.length := by
      clear w
      induction qs with
      | nil => rfl
      | cons q qs ih =>
        change 2 + credit (start p qs) = 2 * qs.length.succ
        omega
    have := w.cost
    omega

/-- The four observations used to select a text write. The lower
observations include all evidence reaching the respective port. -/
structure Bounds (B : Type) where
  centerLower : B
  centerUpper : Option B
  indexLower : B
  indexUpper : Option B

variable {B : Type}

def forced [DecidableEq B] (range text : B) (x : Bounds B) : Bool :=
  decide (x.indexLower = range) || decide (x.indexUpper = some range) ||
  decide (x.centerLower = text) || decide (x.centerUpper = some text)

/-- A reverse index may notify more occurrences, but must include direct
demands, propagated changes and supplies made earlier in this pass. -/
theorem writes_cover [DecidableEq B] {a : Policy S Q (Bounds B)} {notify : S → Entry a → Bool}
    (fresh : ∀ s e, e.last = none → notify s e = true)
    (changed : ∀ s e old, e.last = some old →
      (old.centerLower ≠ (a.observe s e.request).centerLower ∨
       old.centerUpper ≠ (a.observe s e.request).centerUpper ∨
       old.indexLower ≠ (a.observe s e.request).indexLower ∨
       old.indexUpper ≠ (a.observe s e.request).indexUpper) → notify s e = true) :
    Covers notify := by
  intro s e skip
  cases h : e.last with
  | none => simp [fresh s e h] at skip
  | some old =>
    have same := mt (changed s e old h) (by simp [skip])
    simp at same
    rw [Stable, h]
    obtain ⟨c,u,i,v⟩ := old
    cases hx : a.observe s e.request
    simp [hx] at same
    simp [same]

end Yulang.UnifiedInference.ObservedWave
