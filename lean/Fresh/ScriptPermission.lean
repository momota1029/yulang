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

theorem protected_remains (path more : Effect.Path n) (k : Key)
    (denied : (through .glob path).allows k = false) :
    (through .glob (path ++ more)).allows k = false := by
  unfold through at *
  rw [List.foldl_append]
  change (through (through .glob path) more).allows k = false
  exact Bool.eq_false_iff.mpr fun h =>
    Bool.false_ne_true (denied.symm.trans ((through_allows ..).mp h).1)
end Fresh.ScriptPermission
