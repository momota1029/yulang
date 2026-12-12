import Fresh.IntervalWhereMatch

/-! Associated outputs can read head variables and named results of
    children. No child input can refer to a result. -/
namespace Fresh.Interval.Where
open Named (Tree Value)

inductive Dictionary where
  | node (impl : Nat) (answers : Bindings) (children : List Dictionary)
  deriving Repr

def Dictionary.impl : Dictionary → Nat
  | .node i _ _ => i

def Dictionary.answer (k : Nat) : Dictionary → Option Value
  | .node _ ys _ => lookup k ys

inductive Source where
  | input (i : Nat)
  | child (index key : Nat)

abbrev Output := Tree Source

def read (σ : Named.Env) (ds : List Dictionary) : Output → Option Value
  | .var (.input i) => some (σ i)
  | .var (.child j k) => ds[j]?.bind (Dictionary.answer k)
  | .any => some .any
  | .atom a => some (.atom a)
  | .app f a => (read σ ds a).map (.app f)
  | .arr a b => (read σ ds a).bind fun x => (read σ ds b).map (.arr x)

def inScope (p : Pattern) (n : Nat) : Output → Bool
  | .var (.input i) => decide (i ∈ p.variables)
  | .var (.child j _) => decide (j < n)
  | .app _ a => inScope p n a
  | .arr a b => inScope p n a && inScope p n b
  | _ => true

theorem read_agree {p n} {σ τ : Named.Env} {t} (ok : inScope p n t = true)
    (eq : ∀ i ∈ p.variables, σ i = τ i) (ds) : read σ ds t = read τ ds t := by
  induction t with
  | var s =>
    cases s with
    | input i => rw [read,read,eq i (of_decide_eq_true ok)]
    | child => rfl
  | app _ a ih => rw [read,read,ih ok]
  | arr a b ha hb =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    rw [read,read,ha l,hb r]
  | _ => rfl

structure Rule where
  head : Pattern
  needs : List Pattern := []
  outputs : List (Nat × Output) := []
  equations : List (Output × Output) := []

private theorem all_agree {α : Type} {f g : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.all f = xs.all g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.all_cons,List.all_cons,h.1,ih h.2]

private theorem mapM_agree {α β : Type} {f g : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.mapM_cons,List.mapM_cons,h.1,ih h.2]

namespace Rule
variable (r : Rule)

def Valid :=
  (∀ c ∈ r.needs, Smaller c r.head) ∧
  (r.outputs.map Prod.fst).Nodup ∧
  (∀ x ∈ r.outputs, inScope r.head r.needs.length x.2 = true) ∧
  ∀ e ∈ r.equations, inScope r.head r.needs.length e.1 = true ∧
    inScope r.head r.needs.length e.2 = true

def check :=
  (r.needs.all fun c => smaller c r.head) &&
    (decide (r.outputs.map Prod.fst).Nodup &&
    ((r.outputs.all fun x => inScope r.head r.needs.length x.2) &&
      r.equations.all fun e => inScope r.head r.needs.length e.1 && inScope r.head r.needs.length e.2))

theorem check_exact : r.check = true ↔ r.Valid := by
  simp only [check,Valid,Bool.and_eq_true,List.all_eq_true,smaller_exact,decide_eq_true_eq]

def children (σ) := r.needs.map (fun c => c.apply σ)

def satisfied (σ ds) (e : Output × Output) :=
  match read σ ds e.1, read σ ds e.2 with
  | some a, some b => decide (a = b)
  | _, _ => false

def produce (σ : Named.Env) (ds : List Dictionary) : Option Bindings :=
  if r.equations.all (satisfied σ ds) then
    r.outputs.mapM fun x => (read σ ds x.2).map (Prod.mk x.1)
  else none

variable {r} {σ τ : Named.Env}

theorem children_agree (ok : r.Valid) (eq : ∀ i ∈ r.head.variables, σ i = τ i) :
    r.children σ = r.children τ :=
  List.map_congr_left fun c m => Pattern.agree fun i h => eq i ((ok.1 c m).captured h)

theorem produce_agree (ok : r.Valid) (eq : ∀ i ∈ r.head.variables, σ i = τ i) (ds) :
    r.produce σ ds = r.produce τ ds := by
  have same : r.equations.all (satisfied σ ds) = r.equations.all (satisfied τ ds) := by
    apply all_agree
    intro e m
    obtain ⟨l,h⟩ := ok.2.2.2 e m
    unfold satisfied
    rw [read_agree l eq,read_agree h eq]
  unfold produce
  rw [same]
  split
  · apply mapM_agree
    intro x m
    rw [read_agree (ok.2.2.1 x m) eq]
  · rfl

theorem decreases (ok : r.Valid) {g b} (hit : r.head.apply σ = g) (m : b ∈ r.children σ) :
    b.mass < g.mass := by
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
  exact hit ▸ (ok.1 c h).decreases σ

end Rule
end Fresh.Interval.Where
