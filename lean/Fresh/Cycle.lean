import Fresh.Compress

namespace Fresh.Cycle

/-- Parity along the contravariant input spine of a finite tree. -/
def odd : Input → Bool
  | .arr a _ => !odd a
  | _ => false

/-- An odd demand forces an odd producer. Taking a function input reverses
    the order, so at that step we use the contrapositive. -/
theorem odd_sub {x y} (le : Small.Sub x y) (hy : odd y = true) : odd x = true := by
  cases y with
  | arr c d =>
    have eq := (Small.align le (by simp)).1
    cases x <;> simp [Small.head] at eq
    rw [Small.sub_arr] at le
    simp [odd] at hy ⊢
    rw [← Bool.not_eq_true]
    exact fun h => Bool.false_ne_true (hy.symm.trans (odd_sub le.1 h))
  | _ => simp [odd] at hy
termination_by sizeOf x + sizeOf y
decreasing_by simp_wf; simp_all only [Input.arr.sizeOf_spec] <;> omega

/-- A union must meet a demand in both arms. Never meets every demand. -/
def positive : Ty → Bool
  | .never => true
  | .arr a _ => !odd a
  | .join x y => positive x && positive y
  | _ => false

theorem positive_input (x : Input) : positive x.ty = odd x := by
  cases x <;> rfl

theorem positive_test (x : Ty) (a : Input) (pass : accepts x a.test = true)
    (ha : odd a = true) : positive x = true := by
  induction x with
  | never => rfl
  | join _ _ il ir =>
    simp only [accepts, Bool.and_eq_true] at pass
    exact Bool.and_eq_true_iff.mpr ⟨il pass.1, ir pass.2⟩
  | arr b t =>
    cases a with
    | arr c d =>
      simp [Input.test, accepts] at pass
      simp [positive, odd] at ha ⊢
      have le : Small.Sub c b := (input_exact _ _).mp pass.1
      cases h : odd b
      · rfl
      · exact False.elim (Bool.false_ne_true (ha.symm.trans (odd_sub le h)))
    | _ => simp [odd] at ha
  | _ => cases a <;> simp [Input.test, accepts, odd] at ha pass

theorem call_clause (f a : Ty) (ok : accepts f (.call a .any) = true) :
    positive f = true ∨ positive a = true := by
  induction f with
  | never => exact .inl rfl
  | arr i b =>
    simp only [accepts, Bool.and_eq_true] at ok
    cases h : odd i with
    | true => exact .inr (positive_test _ _ ok.1 h)
    | false => exact .inl (by simp [positive, h])
  | join x y ix iy =>
    simp only [accepts, Bool.and_eq_true] at ok
    rcases ix ok.1 with hx | ha
    · rcases iy ok.2 with hy | ha
      · exact .inl (by simp [positive, hx, hy])
      · exact .inr ha
    · exact .inr ha
  | _ => simp [accepts] at ok

/-- Binder and application ids live in separate namespaces. -/
inductive Key where
  | gate (i : Nat)
  | slot (i : Nat)
  deriving DecidableEq, Repr

structure Model where
  inputs : Assignment
  gates : Nat → Ty

def Key.read (σ : Model) : Key → Ty
  | .gate i => σ.gates i
  | .slot i => (σ.inputs i).ty

abbrev Lit := Key × Bool

def flip (x : Lit) : Lit := (x.1, !x.2)

def Holds (σ : Model) (l : Lit) := positive (l.1.read σ) = l.2

/-- Only parameters and lambdas give complementary literals. Flatten
    unions into the accumulator; other shapes are left to refinement. -/
def collect : Symbolic → List Lit → List Lit
  | .arr i _, tail => (.slot i, false) :: tail
  | .param i, tail => (.slot i, true) :: tail
  | .join a b, tail => collect a (collect b tail)
  | _, tail => tail

theorem literal_ok {t : Symbolic} {σ : Model} {l : Lit} {tail}
    (h : l ∈ collect t tail) (ok : positive (t.eval σ.inputs) = true) :
    Holds σ l ∨ l ∈ tail := by
  induction t generalizing tail with
  | arr =>
    simp only [collect, List.mem_cons] at h
    rcases h with rfl | h
    · left; simp [Holds, Key.read, positive_input]
      simpa [Symbolic.eval, positive] using ok
    · exact .inr h
  | param =>
    simp only [collect, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inl ok
    · exact .inr h
  | join a b ia ib =>
    simp [Symbolic.eval, positive] at ok
    exact (ia h ok.1).elim Or.inl (fun hb => ib hb ok.2)
  | _ => exact .inr h

theorem literal_single {t : Symbolic} {σ : Model} {l : Lit}
    (h : l ∈ collect t []) (ok : positive (t.eval σ.inputs) = true) : Holds σ l :=
  (literal_ok h ok).resolve_right (by simp)

abbrev Edge := Lit × Lit

/-- For a call f a introduce one gate representing the polarity of a.
    This factors the implications without taking the product of two unions. -/
def pair (p q : Lit) : List Edge := [(flip p, q), (flip q, p)]

def edges : Constraint × Nat → List Edge
  | (.callable f a, i) =>
    let g : Lit := (.gate i, true)
    (collect f []).flatMap (fun p => pair p g) ++
      (collect a []).flatMap (fun q => pair (flip g) q)
  | _ => []

def model (cs : List Constraint) (σ : Assignment) : Model :=
  ⟨σ, fun i => match cs[i]? with
    | some (.callable _ a) => a.eval σ
    | _ => .top⟩

theorem flipped {σ l} (h : Holds σ (flip l)) : ¬Holds σ l := by
  unfold Holds flip at *
  simp only at h
  intro eq
  rw [eq] at h
  cases hl : l.2 <;> simp [hl] at h

theorem pair_ok {σ p q} (clause : Holds σ p ∨ Holds σ q)
    {e} (mem : e ∈ pair p q) (h : Holds σ e.1) : Holds σ e.2 := by
  simp only [pair, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl
  · exact clause.resolve_left (flipped h)
  · exact clause.resolve_right (flipped h)

theorem edge_ok {cs : List Constraint} {σ c i} (idx : cs[i]? = some c)
    (ok : Constraint.check σ c = true) {e} (mem : e ∈ edges (c, i))
    (h : Holds (model cs σ) e.1) : Holds (model cs σ) e.2 := by
  cases c <;> simp only [edges, List.mem_append, List.mem_flatMap, List.mem_nil_iff] at mem
  rename_i f a
  rcases mem with ⟨p, hp, he⟩ | ⟨q, hq, he⟩
  · apply pair_ok _ he h
    rcases call_clause _ _ ok with hf | ha
    · exact .inl (literal_single hp hf)
    · exact .inr (by simp [Holds, Key.read, model, idx, ha])
  · apply pair_ok _ he h
    cases ha : positive (a.eval σ)
    · exact .inl (by simp [Holds, flip, Key.read, model, idx, ha])
    · exact .inr (literal_single hq ha)

/-- Two signs for each of two kinds of key. -/
def index : Lit → Nat
  | (.gate i, false) => 4*i
  | (.gate i, true) => 4*i+1
  | (.slot i, false) => 4*i+2
  | (.slot i, true) => 4*i+3

theorem index_inj {x y} (eq : index x = index y) : x = y := by
  rcases x with ⟨(_ | _), (_ | _)⟩ <;> rcases y with ⟨(_ | _), (_ | _)⟩ <;>
    simp [index] at eq ⊢ <;> omega

abbrev Graph := Array (List Lit)

def addEdge (g : Graph) (e : Edge) : Graph :=
  g.modify (index e.1) (e.2 :: ·)

def Closed (σ : Model) (g : Graph) :=
  ∀ x, Holds σ x → ∀ y ∈ g[index x]?.getD [], Holds σ y

theorem build_closed {σ es} (valid : ∀ e ∈ es, Holds σ e.1 → Holds σ e.2)
    (g : Graph) (hg : Closed σ g) : Closed σ (List.foldl addEdge g es) := by
  induction es generalizing g with
  | nil => exact hg
  | cons a es ih =>
    apply ih (fun e he => valid e (by simp [he]))
    intro x hx y hy
    rw [addEdge, Array.getElem?_modify] at hy
    split at hy
    · rename_i eq
      have same := index_inj eq
      subst x
      cases h : g[index a.1]? with
      | none => simp [h] at hy
      | some l =>
        simp only [h, Option.map_some, Option.getD_some, List.mem_cons] at hy
        rcases hy with rfl | m
        · exact valid a (by simp) hx
        · exact hg _ hx y (by simpa [h] using m)
    · exact hg x hx y hy

/-- The queue starts with one literal. Each edge can enqueue at most one more
    literal, since a vertex is expanded only on its first visit. -/
def reaches (g : Graph) (goal : Lit) : Nat → List Lit → Array Bool → Bool
  | 0, _, _ | _, [], _ => false
  | n+1, x :: rest, seen =>
    if x == goal then true
    else if seen[index x]?.getD false then reaches g goal n rest seen
    else reaches g goal n (g[index x]?.getD [] ++ rest) (seen.setIfInBounds (index x) true)

theorem reaches_ok {σ g} (hg : Closed σ g) {goal n todo seen}
    (start : ∀ x ∈ todo, Holds σ x) (h : reaches g goal n todo seen = true) :
    Holds σ goal := by
  induction n generalizing todo seen with
  | zero => contradiction
  | succ n ih =>
    cases todo with
    | nil => contradiction
    | cons x rest =>
      have hx := start x (by simp)
      rw [reaches] at h
      split at h
      · rename_i eq
        exact (beq_iff_eq.mp eq) ▸ hx
      · split at h
        · exact ih (fun y hy => start y (by simp [hy])) h
        · apply ih _ h
          intro y hy
          exact (List.mem_append.mp hy).elim (hg x hx y) (fun m => start y (by simp [m]))

def capacity (es : List Edge) : Nat :=
  es.foldl (fun n e => max n (max (index e.1) (index e.2) + 1)) 0

/-- An implication contradiction needs both signs. If no call can contribute a
    pair of negative literals, setting every binder positive is consistent. -/
def hasLambda : Symbolic → Bool
  | .arr .. => true
  | .join a b => hasLambda a || hasLambda b
  | _ => false

def candidate : Constraint → Bool
  | .callable f a => hasLambda f && hasLambda a
  | _ => false

def graphConflict (cs : List Constraint) : Bool :=
  let es := cs.zipIdx.flatMap edges
  let n := es.length + 1
  let size := capacity es
  let g := es.foldl addEdge (Array.replicate size [])
  let seen := Array.replicate size false
  es.any fun e =>
    let l := e.1
    l.2 && !e.2.2 && reaches g (flip l) n [l] seen && reaches g l n [flip l] seen

def conflict (cs : List Constraint) : Bool :=
  cs.any candidate && graphConflict cs

theorem no_conflict_of_checks {cs : List Constraint} {σ}
    (ok : cs.all (Constraint.check σ) = true) : conflict cs = false := by
  let es := cs.zipIdx.flatMap edges
  let μ := model cs σ
  have hg : Closed μ (es.foldl addEdge (Array.replicate (capacity es) [])) := by
    apply build_closed
    · intro e he
      obtain ⟨⟨c,i⟩, hc, m⟩ := List.mem_flatMap.mp he
      have idx : cs[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hc
      exact edge_ok idx (List.all_eq_true.mp ok c (List.mem_of_getElem? idx)) m
    · intro x hx e he
      rw [Array.getElem?_replicate] at he
      split at he <;> contradiction
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨⟨l, _⟩, _, hl⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp bad).2
  obtain ⟨pair, back⟩ := Bool.and_eq_true_iff.mp hl
  have forward := (Bool.and_eq_true_iff.mp pair).2
  have one : Holds μ l ∨ Holds μ (flip l) := by
    unfold Holds flip
    simp only
    cases positive (l.1.read μ) <;> cases l.2 <;> simp
  rcases one with yes | no
  · exact flipped (reaches_ok hg (by simpa using yes) forward) yes
  · exact flipped no (reaches_ok hg (by simpa using no) back)

theorem no_conflict {s : Scheme} (h : s.Satisfiable) :
    conflict s.output.constraints = false := by
  obtain ⟨xs, _, ok⟩ := h
  exact no_conflict_of_checks ok

end Fresh.Cycle
