import Std

/-!
# Which continuations only return?

An instruction address denotes the *next* operation to execute. For
example Invoke at p asks about p+1. The reference VM follows only Jump,
whereas either kind of branch makes its destination a forbidden interior
of a fused command. These facts hold independently of the operand types,
call targets, reachability and the nesting of branches.

Forward concerns instructions in one body. It does not constrain loops
between script steps, recursion between bodies, or the passage of time.
-/
namespace Yulang.Jump

inductive Op where
  | ret | jump (to : Nat) | test (to : Nat)
  | get | binary | invoke | other
  deriving DecidableEq, Repr

abbrev Code := Array Op

def Edge (c : Code) (i d : Nat) : Prop :=
  c[i]? = some (.jump d) ∨ c[i]? = some (.test d)

def Forward (c : Code) : Prop :=
  ∀ i d, Edge c i d → i < d ∧ d < c.size

inductive Returns (c : Code) : Nat → Prop
  | stop {i} : c[i]? = some .ret → Returns c i
  | hop {i d} : c[i]? = some (.jump d) → Returns c d → Returns c i

variable {c : Code} {i d : Nat}

theorem Returns.inRange (h : Returns c i) : i < c.size := by
  cases h with
  | stop e | hop e => exact (Array.getElem?_eq_some_iff.mp e).choose

theorem returns_iff : Returns c i ↔
    c[i]? = some .ret ∨ ∃ d, c[i]? = some (.jump d) ∧ Returns c d := by
  constructor
  · rintro (_|_)
    · exact .inl ‹_›
    · exact .inr ⟨_,‹_›,‹_›⟩
  · rintro (h | ⟨_,e,h⟩)
    · exact .stop h
    · exact .hop e h

/-- The loop in vm::returns, counting visited instructions (including
the final instruction whose opcode is tested again). -/
inductive Chase (c : Code) : Nat → Nat → Bool → Prop
  | done {i op} : c[i]? = some op → (∀ d, op ≠ .jump d) → Chase c i 1 (op == .ret)
  | hop {i d k b} : c[i]? = some (.jump d) → Chase c d k b → Chase c i (k+1) b

theorem Chase.correct {k b} (h : Chase c i k b) : b = true ↔ Returns c i := by
  induction h with
  | done e no => rw [returns_iff]; simp [e,no]
  | hop e _ ih => rw [returns_iff]; simp [e,ih]

/-- The natural variant is the length of the remaining suffix. -/
theorem chase_total {i : Nat} (ok : Forward c) (hi : i < c.size) :
    ∃ k b, Chase c i k b ∧ i + k ≤ c.size := by
  have e := Array.getElem?_eq_getElem hi
  by_cases hj : ∃ d, c[i] = .jump d
  · obtain ⟨d,hd⟩ := hj
    rw [hd] at e
    obtain ⟨lt,bd⟩ := ok _ _ (.inl e)
    obtain ⟨k,b,h,hk⟩ := chase_total ok bd
    exact ⟨_,_,.hop e h,by omega⟩
  · exact ⟨_,_,.done e (not_exists.mp hj),hi⟩
termination_by c.size - i

/-- The count of Jump/Return dispatches skipped after a successful
callee. The result value and stack prefix are untouched along the chain.
This is separate from *probing* the continuation to decide tailness. -/
inductive ReturnPath (c : Code) : Nat → Nat → Prop
  | ret {i : Nat} : c[i]? = some .ret → ReturnPath c i 1
  | jump {i d k : Nat} : c[i]? = some (.jump d) → ReturnPath c d k → ReturnPath c i (k+1)

theorem returnPath_iff {k} : ReturnPath c i k ↔ Chase c i k true := by
  constructor
  · intro h
    induction h with
    | ret e => exact .done e (by simp)
    | jump e _ ih => exact .hop e ih
  · generalize hb : true = b
    intro h
    induction h with
    | done e _ =>
      have eq := beq_iff_eq.mp hb.symm
      exact .ret (eq ▸ e)
    | hop e _ ih => exact .jump e (ih hb)

/-! ## Reverse pass -/

structure Site where
  tail : Bool := false
  target : Bool := false
  deriving DecidableEq, Repr

abbrev Table := Array Site

def tail (t : Table) (i : Nat) := (t[i]?.getD {}).tail
def target (t : Table) (i : Nat) := (t[i]?.getD {}).target

/-- Shared with the Rust emitter. -/
inductive Rule where
  | finish | edge (follow : Bool) | skip

def classify : Op → Rule
  | .ret => .finish
  | .jump _ => .edge true
  | .test _ => .edge false
  | _ => .skip

def dest : Op → Nat
  | .jump d | .test d => d
  | _ => 0

def markTail (t : Table) (i : Nat) : Table := t.modify i fun s => {s with tail := true}
def markTarget (t : Table) (i : Nat) : Table := t.modify i fun s => {s with target := true}

def valid (n i : Nat) (op : Op) : Bool :=
  match classify op with
  | .edge _ => decide (i < dest op ∧ dest op < n)
  | _ => true

def step (t : Table) (i : Nat) (op : Op) : Table :=
  match classify op with
  | .skip => t
  | .finish => markTail t i
  | .edge follow =>
    let d := dest op
    let u := markTarget t d
    if follow && tail t d then markTail u i else u

/-- One instruction fetch. At most one target write, one successor
tail lookup and one tail write. No caller sees this ghost counter. -/
def touches (t : Table) (op : Op) : Nat :=
  match classify op with
  | .skip => 1
  | .finish | .edge false => 2
  | .edge true => if tail t (dest op) then 4 else 3

def sweep (c : Code) : Nat → Table → Nat → Option (Table × Nat)
  | 0, t, k => some (t,k)
  | n+1, t, k => do
    let op ← c[n]?
    guard (valid c.size n op)
    sweep c n (step t n op) (k + touches t op)

def index (c : Code) := sweep c c.size (.replicate c.size {}) c.size

private theorem valid_iff {op} (e : c[i]? = some op) :
    valid c.size i op = true ↔ ∀ d, Edge c i d → i < d ∧ d < c.size := by
  cases op <;> simp [Edge,e,valid,classify,dest] <;> exact decide_eq_true_iff

private theorem tail_mark (t : Table) (h : i < t.size) :
    tail (markTail t i) d = true ↔ i = d ∨ tail t d = true := by
  by_cases he : i = d
  · subst d; simp [tail,markTail,Array.getElem_modify,h]
  simp [tail,markTail,Array.getElem?_modify,he]

private theorem target_mark (t : Table) (h : i < t.size) :
    target (markTarget t i) d = true ↔ i = d ∨ target t d = true := by
  by_cases he : i = d
  · subst d; simp [target,markTarget,Array.getElem_modify,h]
  simp [target,markTarget,Array.getElem?_modify,he]

@[simp] private theorem target_other (t : Table) :
    target (markTail t i) d = target t d := by
  simp only [target,markTail,Array.getElem?_modify]
  split <;> cases t[d]? <;> rfl

@[simp] private theorem tail_other (t : Table) :
    tail (markTarget t i) d = tail t d := by
  simp only [tail,markTarget,Array.getElem?_modify]
  split <;> cases t[d]? <;> rfl

structure Suffix (c : Code) (n : Nat) (t : Table) : Prop where
  size : t.size = c.size
  tails : ∀ j, tail t j = true ↔ n ≤ j ∧ Returns c j
  targets : ∀ j, target t j = true ↔ ∃ p, n ≤ p ∧ Edge c p j

private theorem extend {t op} (s : Suffix c (i+1) t) (e : c[i]? = some op)
    (ok : valid c.size i op = true) : Suffix c i (step t i op) := by
  have hi : i < t.size := s.size ▸ (Array.getElem?_eq_some_iff.mp e).choose
  have edge := (valid_iff e).mp ok
  constructor
  · cases op <;> simp [step,classify,markTail,markTarget,s.size,dest] <;> split <;>
      simp [s.size]
  · intro j
    suffices tail (step t i op) j = true ↔ i = j ∧ Returns c i ∨ tail t j = true by
      rw [this,s.tails]; by_cases he : i = j
      · subst i; simp
      · simp [he,show i+1 ≤ j ↔ i ≤ j by omega]
    cases op with
    | jump to =>
      have hd := edge to (.inl e)
      simp only [step,classify,dest,Bool.true_and]
      rw [returns_iff]
      split
      · rename_i ht
        have hr := ((s.tails to).mp ht).2
        simp [tail_mark _ (show i < (markTarget t to).size by simpa [markTarget]),e,hr]
      · rename_i ht
        rw [s.tails] at ht
        simp [e,show ¬ Returns c to by exact fun h => ht ⟨hd.1,h⟩]
    | _ => rw [returns_iff]; simp [step,classify,tail_mark _ hi,e]
  · intro j
    suffices target (step t i op) j = true ↔ Edge c i j ∨ target t j = true by
      rw [this,s.targets]
      constructor
      · rintro (h | ⟨p,le,h⟩)
        · exact ⟨i,Nat.le_refl _,h⟩
        · exact ⟨p,by omega,h⟩
      · rintro ⟨p,le,h⟩
        rcases Nat.eq_or_lt_of_le le with rfl | lt
        · exact Or.inl h
        · exact Or.inr ⟨p,lt,h⟩
    cases op with
    | jump to =>
      have hd : to < t.size := s.size ▸ (edge to (.inl e)).2
      simp only [step,classify,dest,Bool.true_and]
      split <;> simp [target_mark _ hd, Edge, e]
    | test to =>
      have hd : to < t.size := s.size ▸ (edge to (.inr e)).2
      simp [step,classify,dest,target_mark _ hd,Edge,e]
    | _ => simp [step,classify,Edge,e]

private theorem initial (c : Code) : Suffix c c.size (.replicate c.size {}) := by
  constructor
  · simp
  · intro j
    have hn : ¬ (c.size ≤ j ∧ Returns c j) :=
      fun ⟨le,hr⟩ => Nat.not_lt.mpr le hr.inRange
    simp only [tail,Array.getElem?_replicate]
    split <;> simp [hn]
  · intro j
    have hn : ¬ ∃ p, c.size ≤ p ∧ Edge c p j := by
      rintro ⟨p,le,h⟩
      simp [Edge,Array.getElem?_eq_none le] at h
    simp only [target,Array.getElem?_replicate]
    split <;> simp [hn]

private theorem sweep_total (ok : Forward c) {n t} (s : Suffix c n t)
    (hn : n ≤ c.size) (k : Nat) :
    ∃ u m, sweep c n t k = some (u,m) ∧ Suffix c 0 u ∧ m ≤ k + 4*n := by
  induction n generalizing t k with
  | zero => exact ⟨_,_,rfl,s,by omega⟩
  | succ n ih =>
    have e := Array.getElem?_eq_getElem (show n < c.size from hn)
    have hv := (valid_iff e).mpr (ok n)
    obtain ⟨u,m,h,hu,hm⟩ := ih (extend s e hv) (by omega) (k + touches t c[n])
    have ht : touches t c[n] ≤ 4 := by
      unfold touches; split <;> first | omega | split <;> omega
    exact ⟨_,_,by simpa [sweep,e,hv,guard] using h,hu,by omega⟩

private theorem sweep_edges {n t k y} (hn : n ≤ c.size) (h : sweep c n t k = some y) :
    ∀ i < n, ∀ d, Edge c i d → i < d ∧ d < c.size := by
  induction n generalizing t k with
  | zero => simp
  | succ n ih =>
    have e := Array.getElem?_eq_getElem (show n < c.size from hn)
    by_cases hv : valid c.size n c[n] = true
    · simp [sweep,e,hv,guard] at h
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact (valid_iff e).mp hv
      exact ih (by omega) h i lt
    · simp [sweep,e,hv,guard] at h; cases h

/-- All and only malformed branch targets are rejected in this pass.
Unsupported instructions, operands and missing Invoke continuations
are checked separately when building the tape. -/
theorem accepted_iff : (∃ y, index c = some y) ↔ Forward c := by
  constructor
  · rintro ⟨y,h⟩ i d edge
    have hi : i < c.size := by
      rcases edge with e|e <;> exact (Array.getElem?_eq_some_iff.mp e).choose
    exact sweep_edges (Nat.le_refl _) h i hi d edge
  · intro ok
    obtain ⟨_,_,h,_⟩ := sweep_total ok (initial c) (Nat.le_refl _) c.size
    exact ⟨_,h⟩

/-- Including the initial clear to default sites, at most 5n indexed
site/instruction accesses, followed by one array access per query.
The bound uses unit-cost indexing and exclusive in-place updates. -/
theorem indexed {t k} (h : index c = some (t,k)) :
    Forward c ∧ k ≤ 5*c.size ∧ t.size = c.size ∧
    (∀ i, tail t i = true ↔ Returns c i) ∧
    (∀ d, target t d = true ↔ ∃ i, Edge c i d) := by
  have ok : Forward c := accepted_iff.mp ⟨_,h⟩
  obtain ⟨_,_,hs,s,hk⟩ := sweep_total ok (initial c) (Nat.le_refl _) c.size
  unfold index at h
  rw [h] at hs
  cases hs
  exact ⟨ok,by omega,s.size,by simpa using s.tails,by simpa using s.targets⟩

/-- Uniform agreement at every legal pc, including unreachable ones.
The reference loop can visit the entire suffix. The cached answer is a
single field of the site at exactly that pc. -/
theorem agrees {t k} (h : index c = some (t,k)) (hi : i < c.size) :
    ∃ cost, Chase c i cost (tail t i) ∧ i + cost ≤ c.size ∧
      (tail t i = true ↔ ReturnPath c i cost) := by
  obtain ⟨ok,_,_,ans,_⟩ := indexed h
  obtain ⟨cost,b,hc,le⟩ := chase_total ok hi
  have eq : tail t i = b := Bool.eq_iff_iff.mpr ((ans i).trans hc.correct.symm)
  refine ⟨cost,by rwa [eq],le,?_⟩
  rw [eq,returnPath_iff]
  exact ⟨fun e => e ▸ hc,fun h' => hc.correct.mpr (h'.correct.mp rfl)⟩

end Yulang.Jump
