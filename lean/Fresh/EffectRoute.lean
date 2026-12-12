import Fresh.EffectArmBody

/-! Stack order is innermost first. A resolved operation key and its
    origin are enough to infer the handler. No caller type participates
    in lookup. A miss can be completed by a later outer stack. -/
namespace Fresh.Effect.Route
variable {h : Nat} {β : Type}

inductive Mode where
  | shallow
  | reinstall
  deriving DecidableEq, Repr

structure Frame (h : Nat) (β : Type) where
  target : Mark h
  mode : Mode
  arm : β

abbrev Stack (h : Nat) (β : Type) := List (Frame h β)

def Frame.resume (f : Frame h β) (s : Stack h β) :=
  match f.mode with
  | .shallow => s
  | .reinstall => f :: s

def pick (o : Mark h) : Stack h β → Option (Frame h β × Stack h β)
  | [] => none
  | f :: s =>
    if o = f.target then some (f,f.resume s)
    else (pick o s).map fun (g,t) => (g,f :: t)

inductive First (o : Mark h) :
    Stack h β → Frame h β → Stack h β → Prop where
  | hit {f s} (same : o = f.target) : First o (f :: s) f (f.resume s)
  | skip {f s g t} (miss : o ≠ f.target) (next : First o s g t) :
      First o (f :: s) g (f :: t)

theorem pick_exact (o : Mark h) (s : Stack h β) (f t) :
    pick o s = some (f,t) ↔ First o s f t := by
  constructor
  · induction s generalizing t with
    | nil => simp [pick]
    | cons g s ih =>
      rw [pick]
      split
      · intro eq
        cases eq
        exact .hit (by assumption)
      · intro eq
        obtain ⟨⟨x,u⟩,ok,m⟩ := Option.map_eq_some_iff.mp eq
        cases m
        exact .skip (by assumption) (ih _ ok)
  · intro first
    induction first with
    | hit eq => simp [pick,eq]
    | skip ne _ ih => simp [pick,ne,ih]

theorem unique {o : Mark h} {s : Stack h β} {f t g u}
    (x : First o s f t) (y : First o s g u) : f = g ∧ t = u :=
  Prod.mk.inj (Option.some.inj (((pick_exact ..).mpr x).symm.trans ((pick_exact ..).mpr y)))

theorem pending (o : Mark h) (s : Stack h β) :
    pick o s = none ↔ ∀ f ∈ s, o ≠ f.target := by
  induction s with
  | nil => simp [pick]
  | cons f s ih =>
    by_cases e : o = f.target <;> simp [pick,e,ih]

theorem before {o : Mark h} {s : Stack h β} {f t}
    (hit : pick o s = some (f,t)) (more) :
    pick o (s ++ more) = some (f,t ++ more) := by
  have rule := (pick_exact ..).mp hit
  clear hit
  induction rule with
  | @hit f s eq =>
    rw [List.cons_append,pick,ite_eq_left eq]
    cases e : f.mode <;> simp [Frame.resume,e]
  | skip ne _ ih => simp [pick,ne,ih]

theorem later {o : Mark h} {s : Stack h β} (miss : pick o s = none) (more) :
    pick o (s ++ more) = (pick o more).map fun (f,t) => (f,s ++ t) := by
  induction s with
  | nil => simp
  | cons f s ih =>
    obtain ⟨ne,rest⟩ := List.forall_mem_cons.mp ((pending ..).mp miss)
    simp [pick,ne,ih ((pending ..).mpr rest),Function.comp_def]

theorem visible_iff (p : Zone h) (path : Path h) (k key : Key) :
    origin p k = origin (descend p path) key ↔ k = key ∧ Exposed path k := by
  rw [← dispatch_iff, capture_exact]

theorem exposed_hit (p : Zone h) (path : Path h) (k : Key) (mode) (a : β) (s)
    (yes : Exposed path k) :
    let f : Frame h β := ⟨origin (descend p path) k,mode,a⟩
    pick (origin p k) (f :: s) = some (f,f.resume s) := by
  dsimp only
  rw [pick,ite_eq_left ((exposed_exact ..).mpr yes)]

/-- The visible stack may contain a different operation of the same
    parent. A mismatch never removes that frame from a continuation. -/
theorem protected_skip (p : Zone h) (path : Path h) (k key : Key) (mode) (a : β) (s)
    (miss : k ≠ key ∨ ¬ Exposed path k) :
    let f : Frame h β := ⟨origin (descend p path) key,mode,a⟩
    pick (origin p k) (f :: s) =
      (pick (origin p k) s).map fun (g,t) => (g,f :: t) := by
  dsimp only
  rw [pick]
  exact ite_eq_right (fun hit => miss.elim (fun ne => ne ((visible_iff ..).mp hit).1)
    (fun no => no ((visible_iff ..).mp hit).2))

end Fresh.Effect.Route
