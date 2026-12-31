import Std

/-!
# Projecting ordered reference events at a declaration boundary

Input events already have lexical sites. Active binders at a site are
supplied by the scope walk, including the exact scope of each default.
Depth is the depth of the body that introduced a binder. At root k,
binders of depth at least k belong to the walk, while the caller supplies
the outer environment separately. Candidate selection (labels, declared
infix operators, captures and annotation eligibility) precedes this model.
-/
namespace Yulang.UnifiedInference.ReadProjection

inductive Mode
  | ordinary
  | path
  | rule (hasTail : Bool)

inductive Event (Name Site Aux : Type)
  | ref (word : Name) (site : Site) (mode : Mode)
  | side (data : Aux)

structure Raw (Name Site Aux : Type) where
  event : Event Name Site Aux
  active : List (Name × Nat)

structure Entry (Name Site Aux : Type) where
  event : Event Name Site Aux
  threshold : Nat

variable {N S A : Type}

/-- The first depth where the nearest active binding is outside the
body. Zero means no binding. Binder order and uniqueness are irrelevant. -/
def threshold [DecidableEq N] (word : N) : List (N × Nat) → Nat
  | [] => 0
  | (x,d) :: bs => if x = word then max (d+1) (threshold word bs) else threshold word bs

def shadowed [DecidableEq N] (word : N) (k : Nat) (bs : List (N × Nat)) : Bool :=
  bs.any fun b => decide (b.1 = word ∧ k ≤ b.2)

theorem threshold_iff [DecidableEq N] (word : N) (k : Nat) (bs : List (N × Nat)) :
    threshold word bs ≤ k ↔ shadowed word k bs = false := by
  induction bs with
  | nil => simp [threshold, shadowed]
  | cons b bs ih =>
    obtain ⟨x,d⟩ := b
    unfold shadowed at ih ⊢
    by_cases eq : x = word
    · simp [threshold, eq, Nat.max_le, Nat.succ_le_iff, ih]
    · simp [threshold, eq]
      simpa using ih

/-- Direct walk: ordinary paths bypass the local test. Rule items
with a path tail still pass through the ordinary binding test. -/
def direct [DecidableEq N] (k : Nat) (bound : N → Bool) (x : Raw N S A) :
    Option (Event N S A) :=
  match x.event with
  | .side _ | .ref _ _ .path => some x.event
  | .ref word _ _ =>
    if bound word || shadowed word k x.active then none else some x.event

def entry [DecidableEq N] (x : Raw N S A) : Entry N S A :=
  ⟨x.event, match x.event with
    | .side _ | .ref _ _ .path => 0
    | .ref word _ _ => threshold word x.active⟩

def summary [DecidableEq N] (xs : List (Raw N S A)) := xs.map entry

def admit (bound : N → Bool) : Event N S A → Bool
  | .side _ | .ref _ _ .path => true
  | .ref word _ _ => !bound word

def cut (k : Nat) (xs : List (Entry N S A)) :=
  xs.filter fun x => decide (x.threshold ≤ k)

def project (k : Nat) (bound : N → Bool) (xs : List (Entry N S A)) :=
  ((cut k xs).map Entry.event).filter (admit bound)

theorem summary_append [DecidableEq N] (xs ys : List (Raw N S A)) :
    summary (xs ++ ys) = summary xs ++ summary ys := List.map_append

theorem project_append (k : Nat) (bound : N → Bool) (xs ys : List (Entry N S A)) :
    project k bound (xs ++ ys) = project k bound xs ++ project k bound ys := by
  simp [project, cut]

/-- A body already cut at an inner root can still be read from an
outer root. This only discards events, with no change to their order. -/
theorem cut_again {k inner : Nat} (h : k ≤ inner) (xs : List (Entry N S A)) :
    cut k (cut inner xs) = cut k xs := by
  unfold cut
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem refilter (k : Nat) (bound more : N → Bool) (xs : List (Entry N S A)) :
    (project k bound xs).filter (admit more) = project k (fun n => bound n || more n) xs := by
  unfold project
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  cases x with
  | side => rfl
  | ref n _ mode => cases mode <;> simp [admit, Bool.and_comm]

theorem project_exact [DecidableEq N] (k : Nat) (bound : N → Bool) (xs : List (Raw N S A)) :
    project k bound (summary xs) = xs.filterMap (direct k bound) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs from rfl, summary_append, project_append,
      List.filterMap_append, ih]
    obtain ⟨event, bs⟩ := x
    suffices single : project k bound (summary [⟨event, bs⟩]) =
        [⟨event, bs⟩].filterMap (direct k bound) by rw [single]
    cases event with
    | side => rfl
    | ref n site mode =>
      cases mode <;> cases hb : bound n <;> cases hs : shadowed n k bs <;>
        simp [summary, project, cut, direct, admit, entry, threshold_iff, hb, hs]

structure Reads (Site Aux : Type) where
  references : List Site := []
  recursive : Bool := false
  qualified : Bool := false
  side : List Aux := []

/-- A qualified path never marks self recursion. A rule item can
contribute both flags. Side events have already passed eligibility checks. -/
def record [DecidableEq N] (name : N) (event : Event N S A) (rest : Reads S A) : Reads S A :=
  match event with
  | .side a => { rest with side := a :: rest.side }
  | .ref _ site .path =>
    { rest with references := site :: rest.references, qualified := true }
  | .ref word site .ordinary =>
    { rest with
      references := site :: rest.references
      recursive := decide (word = name) || rest.recursive }
  | .ref word site (.rule tail) =>
    { rest with
      references := site :: rest.references
      recursive := decide (word = name) || rest.recursive
      qualified := tail || rest.qualified }

def scan [DecidableEq N] (k : Nat) (bound : N → Bool) (name : N)
    (xs : List (Raw N S A)) (rest : Reads S A) :=
  xs.foldr (fun x out => match direct k bound x with
    | none => out
    | some event => record name event out) rest

theorem observations [DecidableEq N] (k : Nat) (bound : N → Bool) (name : N)
    (xs : List (Raw N S A)) (rest : Reads S A) :
    (project k bound (summary xs)).foldr (record name) rest = scan k bound name xs rest := by
  rw [project_exact]
  unfold scan
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.foldr_cons]
    cases direct k bound x <;> simp only [List.foldr_cons, ih]

theorem side_events [DecidableEq N] (k : Nat) (bound : N → Bool) (name : N)
    (xs : List (Raw N S A)) (rest : Reads S A) :
    (scan k bound name xs rest).side =
      (xs.filterMap fun x => match x.event with
        | .side a => some a
        | .ref .. => none) ++ rest.side := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨e, bs⟩ := x
    rw [List.filterMap_cons]
    cases e with
    | side => exact congrArg (List.cons _) ih
    | ref n site mode =>
      cases mode <;> cases hb : bound n <;> cases hs : shadowed n k bs <;>
        simpa [scan, direct, record, hb, hs] using ih

/-- The minimum of a block is computed when building the summary.
An empty block is always skippable. A path or side event forces zero. -/
def minimum (xs : List (Entry N S A)) := (xs.map Entry.threshold).min?

def skip (k : Nat) : Option Nat → Bool
  | none => true
  | some d => decide (k < d)

theorem skip_iff (k : Nat) (xs : List (Entry N S A)) :
    skip k (minimum xs) = true ↔ cut k xs = [] := by
  unfold minimum cut
  rw [List.filter_eq_nil_iff]
  cases result : (xs.map Entry.threshold).min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp result
    simp at empty
    simp [skip, empty]
  | some d =>
    have least := List.le_min?_iff result (x := k+1)
    simpa [skip, Nat.succ_le_iff] using least

theorem skip_mono {k inner : Nat} (h : k ≤ inner) (m : Option Nat)
    (hidden : skip inner m = true) : skip k m = true := by
  cases m with
  | none => rfl
  | some d => exact decide_eq_true (Nat.lt_of_le_of_lt h (of_decide_eq_true hidden))

theorem skip_block (k : Nat) (bound : N → Bool) (front block back : List (Entry N S A))
    (hidden : skip k (minimum block) = true) :
    project k bound (front ++ block ++ back) = project k bound (front ++ back) := by
  have empty : project k bound block = [] := by
    rw [project, (skip_iff k block).mp hidden]
    rfl
  simp [project_append, empty]

theorem skip_append (k : Nat) (xs ys : List (Entry N S A)) :
    skip k (minimum (xs ++ ys)) =
      (skip k (minimum xs) && skip k (minimum ys)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, skip_iff, cut, List.filter_append, List.append_eq_nil_iff]

/-- Cached minima may cover any grouping of the ordered entries. -/
inductive Index (Name Site Aux : Type)
  | leaf (x : Entry Name Site Aux)
  | branch (least : Option Nat) (left right : Index Name Site Aux)
  | empty

def Index.entries : Index N S A → List (Entry N S A)
  | .leaf x => [x]
  | .branch _ l r => l.entries ++ r.entries
  | .empty => []

def Index.Valid : Index N S A → Prop
  | .leaf _ | .empty => True
  | .branch least l r =>
    least = minimum (l.entries ++ r.entries) ∧ l.Valid ∧ r.Valid

def Index.emit (k : Nat) (bound : N → Bool) :
    Index N S A → List (Event N S A) → List (Event N S A)
  | .empty, tail => tail
  | .leaf x, tail =>
    if x.threshold ≤ k && admit bound x.event then x.event :: tail else tail
  | .branch least l r, tail =>
    if skip k least then tail else emit k bound l (emit k bound r tail)

theorem Index.emit_exact (k : Nat) (bound : N → Bool) (t : Index N S A)
    (h : t.Valid) (tail : List (Event N S A)) :
    t.emit k bound tail = project k bound t.entries ++ tail := by
  induction t generalizing tail with
  | empty => rfl
  | leaf x =>
    cases a : admit bound x.event <;> by_cases test : x.threshold ≤ k <;>
      simp [emit, project, cut, entries, a, test]
  | branch least l r ihl ihr =>
    obtain ⟨rfl, hl, hr⟩ := h
    rw [emit, entries]
    split
    · rename_i hidden
      rw [project, (skip_iff k _).mp hidden]
      rfl
    · rw [ihl hl, ihr hr, project_append, List.append_assoc]

theorem indexed_scan [DecidableEq N] (k : Nat) (bound : N → Bool) (name : N)
    (xs : List (Raw N S A)) (t : Index N S A) (ok : t.Valid)
    (covers : t.entries = summary xs) (rest : Reads S A) :
    (t.emit k bound []).foldr (record name) rest = scan k bound name xs rest := by
  rw [Index.emit_exact k bound t ok, covers, List.append_nil, observations]

end Yulang.UnifiedInference.ReadProjection
