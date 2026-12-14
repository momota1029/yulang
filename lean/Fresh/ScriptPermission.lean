import Fresh.EffectVisibility

/-! §5.4–5.5. Store one permission for each callback as it is passed
    on. Its origin test at a new handler is the same as checking all
    intervening boundaries, including any earlier denial. -/
namespace Fresh.ScriptPermission
open Effect

def meet : Permission → Permission → Permission
  | .glob, m | m, .glob => m
  | .hidden, _ | _, .hidden => .hidden
  | .only xs, .only ys => .only (xs.filter (fun p => decide (p ∈ ys)))

theorem meet_allows (a b : Permission) (k : Key) :
    (meet a b).allows k = true ↔ a.allows k = true ∧ b.allows k = true := by
  cases a <;> cases b <;> simp [meet, Permission.allows]

variable {n : Nat}

def through (initial : Permission) (path : Effect.Path n) :=
  path.foldl (fun mask edge => meet mask edge.2) initial

theorem through_allows (path : Effect.Path n) (initial : Permission) (k : Key) :
    (through initial path).allows k = true ↔
    initial.allows k = true ∧ Exposed path k := by
  induction path generalizing initial with
  | nil => simp [through, Exposed]
  | cons x path ih =>
    change (through (meet initial x.2) path).allows k = true ↔ _
    rw [ih, meet_allows]
    simp [Exposed, and_assoc]

theorem dispatch (p : Zone n) (path : Effect.Path n) (k target : Key) :
    (k = target ∧ (through .glob path).allows k = true) ↔
    move root (descend p path) (origin p k) = raw target := by
  rw [capture_exact, through_allows]
  simp [Permission.allows]

/-- A protected function and an argument supplied later can issue the
    very same operation. Only the former crosses the earlier path. -/
theorem later_argument (p : Zone n) (earlier later : Effect.Path n) (k target : Key)
    (hidden : (through .glob earlier).allows k = false) :
    let caller := descend p earlier
    let handler := descend caller later
    move root handler (origin p k) ≠ raw target ∧
    (move root handler (origin caller k) = raw target ↔
      k = target ∧ (through .glob later).allows k = true) := by
  have split (z : Zone n) (xs : Effect.Path n) :
      descend z (xs ++ later) = descend (descend z xs) later := by
    induction xs generalizing z with
    | nil => rfl
    | cons edge xs ih => exact ih _
  dsimp only
  refine ⟨?_,(dispatch ..).symm⟩
  rw [← split]
  intro hit
  have exposed := ((dispatch ..).mpr hit).2
  unfold through at exposed
  rw [List.foldl_append] at exposed
  have yes := ((through_allows later (through .glob earlier) k).mp exposed).1
  exact Bool.false_ne_true (hidden.symm.trans yes)

/-- A forwarded variable can reuse its original capture test at a new
    delimiter. This only identifies visibility, never the signed marks.
    The intervening recursive edges need not be at the same site. -/
theorem forward_same (zone : Zone n) (pre post : Effect.Path n)
    (site : Fin n) (mask : Permission) (hops : List (Fin n)) (k target : Key) :
    let once := pre ++ [(site, mask)]
    let repeated := hops.map fun i => (i, mask)
    move root (descend zone (once ++ repeated ++ post)) (origin zone k) = raw target ↔
      move root (descend zone (once ++ post)) (origin zone k) = raw target := by
  dsimp only
  rw [capture_exact, capture_exact]
  apply and_congr_right
  intro _
  constructor
  · intro h edge mem
    apply h
    rcases List.mem_append.mp mem with a | a
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl a)))
    · exact List.mem_append.mpr (.inr a)
  · intro h edge mem
    rcases List.mem_append.mp mem with a | a
    · rcases List.mem_append.mp a with b | b
      · exact h edge (List.mem_append.mpr (.inl b))
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp b
        exact h (site, mask) (by simp)
    · exact h edge (List.mem_append.mpr (.inr a))

theorem protected_remains (path more : Effect.Path n) (k : Key)
    (denied : (through .glob path).allows k = false) :
    (through .glob (path ++ more)).allows k = false := by
  unfold through at *
  rw [List.foldl_append]
  change (through (through .glob path) more).allows k = false
  exact Bool.eq_false_iff.mpr fun h =>
    Bool.false_ne_true (denied.symm.trans ((through_allows ..).mp h).1)

/-- At a recursive call the callback's code predates these handler
    addresses. Expand the recorded denial at the return frame, after
    searching the callee, and leave all older addresses alone. -/
def cross (denied : Bool) (between hidden : List Nat) :=
  if denied then between ++ hidden else hidden

theorem recursive (path : Effect.Path n) (k : Key) (between hidden : List Nat) (id : Nat) :
    let blocked := cross (!(through .glob path).allows k) between hidden
    id ∉ blocked ↔ id ∉ hidden ∧ (id ∈ between → Exposed path k) := by
  have agreement : (through .glob path).allows k = true ↔ Exposed path k := by
    rw [through_allows]
    simp [Permission.allows]
  simp only [← agreement]
  cases h : (through .glob path).allows k <;> simp [cross,and_comm]

theorem recursive_layers (path : Effect.Path n) (k : Key) (layers : List (List Nat))
    (hidden : List Nat) (denied : (through .glob path).allows k = false) (id : Nat) :
    id ∈ layers.foldl (fun h ids => cross (!(through .glob path).allows k) ids h) hidden ↔
      id ∈ hidden ∨ ∃ ids ∈ layers, id ∈ ids := by
  induction layers generalizing hidden with
  | nil => simp
  | cons ids layers ih =>
    rw [List.foldl_cons,ih]
    simp [cross,denied,or_assoc,or_left_comm]
end Fresh.ScriptPermission
