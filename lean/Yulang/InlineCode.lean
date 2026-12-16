import Yulang.Incremental
import Yulang.InlineTree

/-! Reuse append instructions, never rendered strings. A local denotes a
positive cell number relative to the start of the subtree, including its
children. The embedding and the final client remain current. -/
namespace Yulang.UnifiedInference.QualifiedExecution.InlineTree.Code

abbrev Arg := String ⊕ Nat
abbrev Chunk := List (Arg × Arg) × Arg

def rename (f : Nat → Nat) (c : Chunk) : Chunk :=
  let arg := Sum.map (id : String → String) f
  (c.1.map (Prod.map arg arg), arg c.2)

def emit (base : Nat) := rename (base + ·)
def save (base : Nat) := rename (· - base)

theorem relocate (old new : Nat) (c : Chunk) :
    emit new (save old (emit old c)) = emit new c := by
  have arg (x : Arg) :
      Sum.map (id : String → String) (· - old)
        (Sum.map (id : String → String) (old + ·) x) = x := by
    cases x <;> simp
  have back : save old (emit old c) = c := by
    obtain ⟨cells, out⟩ := c
    change (_, _) = (_, _)
    apply Prod.ext
    · change List.map _ (List.map _ cells) = cells
      induction cells with
      | nil => rfl
      | cons h t ih =>
        obtain ⟨l, r⟩ := h
        simp only [List.map_cons, Prod.map, arg, ih]
    · exact arg out
  rw [back]

variable {K A : Type} [DecidableEq K] (lower : K → Option Chunk)

structure Saved where
  entry : Incremental.Entry lower
  base : Nat

def replay (old : Option (Saved lower)) (k : K) (atCell : Nat) : Option Chunk :=
  match old with
  | some prev =>
    if prev.entry.key = k then
      some (emit atCell (save prev.base (emit prev.base prev.entry.value)))
    else (lower k).map (emit atCell)
  | none => (lower k).map (emit atCell)

theorem replay_exact (old : Option (Saved lower)) (k : K) (atCell : Nat) :
    replay lower old k atCell = (lower k).map (emit atCell) := by
  cases old with
  | none => rfl
  | some prev =>
    simp only [replay]
    split
    · subst k; rw [prev.entry.valid, relocate]; rfl
    · rfl

/- The current traversal supplies the key and base, including the layout
of both child results for a join. A miss can fall back to ordinary lowering.
The proof uses no commutation or idempotence of rendering. -/
variable (current : A → Nat → K × Nat) (cache : A → Option (Saved lower))

def build (step : A → K → Nat → Option Chunk) : List A → Nat → Option (List Chunk)
  | [], _ => some []
  | a :: rest, next => do
    let (k, base) := current a next
    let c ← step a k base
    return c :: (← build step rest (next + c.1.length))

theorem image_exact (t : Tree A) (join : A) (start : Nat) :
    build current (fun a => replay lower (cache a)) (leaves (plan join t)) start =
    build current (fun _ k b => (lower k).map (emit b)) (leaves (plan join t)) start := by
  have eq : (fun a => replay lower (cache a)) =
      (fun (_ : A) k b => (lower k).map (emit b)) :=
    funext fun a => funext fun k => funext fun b => replay_exact lower (cache a) k b
  rw [eq]

/- An edit rebuilds one path. Unchanged siblings supply complete
postorder ranges, including any joins inside them. -/
inductive Path (A : Type) where
  | root
  | left (up : Path A) (right : Tree A)
  | right (up : Path A) (left : Tree A)

def plug : Path A → Tree A → Tree A
  | .root, t => t
  | .left up r, t => plug up (.branch t r)
  | .right up l, t => plug up (.branch l t)

def splice (j : A) : Path A → List A → List A
  | .root, xs => xs
  | .left up r, xs => splice j up ((xs ++ leaves (plan j r)) ++ [j])
  | .right up l, xs => splice j up ((leaves (plan j l) ++ xs) ++ [j])

theorem splice_exact (j : A) (p : Path A) (t : Tree A) :
    splice j p (leaves (plan j t)) = leaves (plan j (plug p t)) := by
  induction p generalizing t with
  | root => rfl
  | left up r ih => exact ih (.branch t r)
  | right up l ih => exact ih (.branch l t)

theorem path_image (p : Path A) (item j : A) (start : Nat) :
    build current (fun a => replay lower (cache a)) (splice j p [item]) start =
    build current (fun _ k b => (lower k).map (emit b))
      (leaves (plan j (plug p (.leaf item)))) start := by
  rw [← image_exact lower current cache, ← splice_exact]
  rfl

/- Frame slot zero is reserved. A private append translated directly
to two pushes/loads and an append reads zero-based globals. -/
def readArg (cells : List String) : Arg → Option String
  | .inl s => some s
  | .inr 0 => none
  | .inr (i+1) => cells[i]?

def operand : Arg → Option Arg
  | .inl s => some (.inl s)
  | .inr 0 => none
  | .inr (i+1) => some (.inr i)

def loadArg (cells : List String) : Arg → Option String
  | .inl s => some s
  | .inr i => cells[i]?

theorem append_exact (cells : List String) (a b : Arg) :
    ((· ++ ·) <$> ((operand a).bind (loadArg cells)) <*> ((operand b).bind (loadArg cells))) =
      ((· ++ ·) <$> readArg cells a <*> readArg cells b) := by
  have same (x : Arg) : (operand x).bind (loadArg cells) = readArg cells x := by
    cases x with
    | inl => rfl
    | inr n => cases n <;> rfl
  rw [same, same]

/- A shared instruction at position i stores its old target j.
The distance i - j survives edits before the whole block. -/
def moved (oldPC newPC target : Nat) := newPC - (oldPC - target)

theorem moved_exact (old new i j : Nat) (back : j < i) :
    moved (old + i) (new + i) (old + j) = new + j ∧
    moved (old + i) (new + i) (old + j) < new + i := by
  unfold moved
  omega

theorem move_twice (old mid new i j : Nat) (back : j < i) :
    moved (mid + i) (new + i) (moved (old + i) (mid + i) (old + j)) =
      moved (old + i) (new + i) (old + j) := by
  rw [(moved_exact old mid i j back).1, (moved_exact mid new i j back).1,
      (moved_exact old new i j back).1]

/- Validation of a contiguous range: each operand is a literal or
a read strictly inside the prefix already produced by the range. -/
def localArg (n : Nat) : Arg → Prop
  | .inl _ => True
  | .inr j => j < n

def closedRange : Nat → List (Arg × Arg) → Prop
  | _, [] => True
  | n, (l,r) :: rest => localArg n l ∧ localArg n r ∧ closedRange (n+1) rest

def slide (old new i : Nat) :=
  Sum.map (id : String → String) (fun j => moved (old+i) (new+i) (old+j))

def shift (old new : Nat) : Nat → List (Arg × Arg) → List (Arg × Arg)
  | _, [] => []
  | i, (l,r) :: rest => (slide old new i l, slide old new i r) :: shift old new (i+1) rest

theorem shared_exact (old new i : Nat) (xs : List (Arg × Arg)) (valid : closedRange i xs) :
    shift old new i xs = (emit new (xs, .inl "")).1 := by
  have arg (n : Nat) (a : Arg) (h : localArg n a) :
      slide old new n a = Sum.map (id : String → String) (new + ·) a := by
    cases a with
    | inl => rfl
    | inr j => exact congrArg Sum.inr (moved_exact old new n j h).1
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hl,hr,tail⟩ := valid
    rw [shift, arg i l hl, arg i r hr, ih _ tail]
    rfl

/- A page summary records how many preceding cells must belong to
the same span. Instructions here are already checked backward reads;
non-appends are excluded before summarizing. -/
def reach (pc : Nat) : Arg → Nat
  | .inl _ => 0
  | .inr j => pc - j

def need : Nat → List (Arg × Arg) → Nat
  | _, [] => 0
  | pc, (l,r) :: rest =>
      max (max (reach pc l) (reach pc r)) (need (pc+1) rest - 1)

theorem need_append (pc : Nat) (xs ys : List (Arg × Arg)) :
    need pc (xs ++ ys) = max (need pc xs) (need (pc + xs.length) ys - xs.length) := by
  induction xs generalizing pc with
  | nil => simp [need]
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    rw [List.cons_append, need, need, ih, List.length_cons,
        show pc + (xs.length + 1) = pc + 1 + xs.length by omega]
    omega

def inside (lo pc : Nat) : Arg → Prop
  | .inl _ => True
  | .inr j => lo ≤ j ∧ j < pc

def withinSpan (lo : Nat) : Nat → List (Arg × Arg) → Prop
  | _, [] => True
  | pc, (l,r) :: rest => inside lo pc l ∧ inside lo pc r ∧ withinSpan lo (pc+1) rest

theorem need_exact (lo pc : Nat) (xs : List (Arg × Arg)) (start : lo ≤ pc)
    (checked : closedRange pc xs) :
    need pc xs ≤ pc - lo ↔ withinSpan lo pc xs := by
  have one (pc : Nat) (a : Arg) (h : localArg pc a) : reach pc a ≤ pc - lo ↔ inside lo pc a := by
    cases a with
    | inl => simp [reach, inside]
    | inr j => change j < pc at h; simp only [reach, inside]; omega
  induction xs generalizing pc with
  | nil => simp [need, withinSpan]
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hl,hr,rest⟩ := checked
    have tail := ih (pc+1) (by omega) rest
    simp only [need, withinSpan, ← one pc _ hl, ← one pc _ hr, ← tail]
    omega

def relative (lo : Nat) (xs : List (Arg × Arg)) :=
  (save lo (xs, .inl "")).1

theorem relative_closed (lo i : Nat) (xs : List (Arg × Arg))
    (h : withinSpan lo (lo+i) xs) : closedRange i (relative lo xs) := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hl,hr,tail⟩ := h
    have arg (a : Arg) (ok : inside lo (lo+i) a) :
        localArg i (Sum.map (id : String → String) (· - lo) a) := by
      cases a with
      | inl => trivial
      | inr j => change lo ≤ j ∧ j < lo+i at ok; change j - lo < i; omega
    exact ⟨arg l hl, arg r hr, ih (i+1) tail⟩

theorem pages_shared (old new : Nat) (xs : List (Arg × Arg))
    (checked : closedRange old xs) (ok : need old xs = 0) :
    shift old new 0 (relative old xs) = (emit new (relative old xs, .inl "")).1 := by
  apply shared_exact
  apply relative_closed
  exact (need_exact old old xs (by omega) checked).mp (by omega)

/- The sequence produced by an append span is independent of every
cell before it. This statement concerns the whole sequence, including
intermediate strings that an enclosing join might read. -/
def execute : List String → List (Arg × Arg) → Option (List String)
  | cells, [] => some cells
  | cells, (l,r) :: rest => do
    let a ← loadArg cells l
    let b ← loadArg cells r
    execute (cells ++ [a ++ b]) rest

theorem execute_emit (prior cells : List String) (xs : List (Arg × Arg)) :
    execute (prior ++ cells) (emit prior.length (xs, .inl "")).1 =
    (execute cells xs).map (prior ++ ·) := by
  have load (ys : List String) (a : Arg) :
      loadArg (prior ++ ys) (Sum.map (id : String → String) (prior.length + ·) a) =
        loadArg ys a := by
    cases a with
    | inl => rfl
    | inr j =>
      change (prior ++ ys)[prior.length + j]? = ys[j]?
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  induction xs generalizing cells with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨l,r⟩ := x
    simp only [emit, rename, Prod.map, List.map_cons, execute, load]
    cases hl : loadArg cells l with
    | none => rfl
    | some a =>
      cases hr : loadArg cells r with
      | none => rfl
      | some b =>
        simp only [List.append_assoc]
        exact ih _

theorem execute_total (cells : List String) (xs : List (Arg × Arg))
    (valid : closedRange cells.length xs) :
    ∃ final, execute cells xs = some final ∧ final.length = cells.length + xs.length := by
  induction xs generalizing cells with
  | nil => exact ⟨cells, rfl, rfl⟩
  | cons x rest ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hl,hr,tail⟩ := valid
    have get (a : Arg) (h : localArg cells.length a) : ∃ v, loadArg cells a = some v := by
      cases a with
      | inl s => exact ⟨s,rfl⟩
      | inr j => exact ⟨cells[j]'h, List.getElem?_eq_getElem h⟩
    obtain ⟨a, ha⟩ := get l hl
    obtain ⟨b, hb⟩ := get r hr
    obtain ⟨ys, run, len⟩ := ih (cells ++ [a ++ b]) (by simpa using tail)
    refine ⟨ys, ?_, ?_⟩
    · simp [execute, ha, hb, run]
    · simp only [List.length_append, List.length_cons, List.length_nil] at len ⊢
      omega

theorem pages_execute (old : Nat) (xs : List (Arg × Arg))
    (checked : closedRange old xs) (ok : need old xs = 0) :
    ∃ results, results.length = xs.length ∧ ∀ prior : List String,
      execute prior (shift old prior.length 0 (relative old xs)) = some (prior ++ results) := by
  have closed : closedRange 0 (relative old xs) :=
    relative_closed old 0 xs ((need_exact old old xs (by omega) checked).mp (by omega))
  obtain ⟨ys, run, len⟩ := execute_total [] _ closed
  refine ⟨ys, by simpa [relative, save, rename] using len, ?_⟩
  intro prior
  rw [pages_shared old _ xs checked ok]
  simpa [run] using execute_emit prior [] (relative old xs)

theorem restore (lo pc : Nat) (xs : List (Arg × Arg)) (h : withinSpan lo pc xs) :
    (emit lo (relative lo xs, .inl "")).1 = xs := by
  induction xs generalizing pc with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hl,hr,tail⟩ := h
    have one (a : Arg) (ok : inside lo pc a) :
        Sum.map (id : String → String) (lo + ·)
          (Sum.map (id : String → String) (· - lo) a) = a := by
      cases a with
      | inl => rfl
      | inr j => exact congrArg Sum.inr (Nat.add_sub_of_le ok.1)
    have t := ih (pc + 1) tail
    simp only [emit, relative, save, rename, List.map_cons, Prod.map, one _ hl, one _ hr] at t ⊢
    rw [t]

theorem execute_append (cells : List String) (xs ys : List (Arg × Arg)) :
    execute cells (xs ++ ys) = (execute cells xs).bind (execute · ys) := by
  induction xs generalizing cells with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    simp only [List.cons_append, execute]
    cases loadArg cells l with
    | none => rfl
    | some a => cases loadArg cells r with
      | none => rfl
      | some b => exact ih _

/- Compare the actual old instructions with their replacement. The
following code is arbitrary and may read even non-final cells. -/
theorem splice_execution (before after : List String) (xs : List (Arg × Arg))
    (checked : closedRange before.length xs) (ok : need before.length xs = 0) :
    ∃ results, execute before xs = some (before ++ results) ∧
      ∀ tail, execute after (shift before.length after.length 0 (relative before.length xs) ++ tail) =
        execute (after ++ results) tail := by
  obtain ⟨ys, _, run⟩ := pages_execute before.length xs checked ok
  refine ⟨ys, ?_, fun tail => ?_⟩
  · have original := run before
    rw [pages_shared _ _ xs checked ok, restore _ _ xs
      ((need_exact _ _ xs (Nat.le_refl _) checked).mp (by omega))] at original
    exact original
  · rw [execute_append, run]
    rfl

open DictionaryParameters

theorem sound {n : Nat} {Key Atom α : Type} [DecidableEq Key]
    (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (t : Tree A) (join : A) (start : Nat)
    (client : List Chunk → Source n Key Atom)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : (build current (fun a => replay lower (cache a)) (leaves (plan join t)) start).bind
      (fun bs => infer δ p Γ ctx (client bs)) = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    ∃ bs, build current (fun _ k b => (lower k).map (emit b)) (leaves (plan join t)) start = some bs ∧
      infer δ p Γ ctx (client bs) = some out ∧
      ∀ g, Reachable δ σ (client bs).requires g → Resolved δ σ g := by
  rw [image_exact] at ok
  obtain ⟨bs, hb, h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨safe, resolved, _⟩ := QualifiedExecution.sound δ p Γ ctx _ out σ c env depth valid h typed inputs
  exact ⟨safe, bs, hb, h, resolved⟩

end Yulang.UnifiedInference.QualifiedExecution.InlineTree.Code
