import Fresh.UnionOpenBoundary

/-! A resolved unary list builder. Preserve each original site for
    casts. For the no-conversion typing, eliminate the private result
    center when the argument flows into the literal. A computed binding
    retains a single shared weak center regardless of occurrence count. -/
namespace Fresh.Interval.UnionFlow.OpenFlow.Builder

inductive Element (α : Type) where
  | input (site : Nat)
  | fixed (site : Nat) (source : α)
  deriving Repr, DecidableEq

structure Summary (α : Type) where
  fixed : List α
  copies : Bool
  deriving Repr, DecidableEq

variable {α : Type}

def summarize : List (Element α) → Summary α
  | [] => ⟨[],false⟩
  | .fixed _ a :: es =>
    let q := summarize es
    ⟨a :: q.fixed,q.copies⟩
  | .input _ :: es => {summarize es with copies := true}

def Provides (es : List (Element α)) (x y : Ty α) :=
  ∀ e ∈ es, match e with
    | .input _ => Sub x y
    | .fixed _ a => y a

def Summary.lower (q : Summary α) (x : Ty α) : Ty α :=
  fun a => (q.copies = true ∧ x a) ∨ a ∈ q.fixed

theorem principal (es : List (Element α)) (x y) :
    Sub ((summarize es).lower x) y ↔ Provides es x y := by
  have h (q : Summary α) :
      Sub (q.lower x) y ↔ (q.copies = true → Sub x y) ∧ ∀ a ∈ q.fixed, y a := by
    exact ⟨fun h => ⟨fun v a m => h _ (.inl ⟨v,m⟩),fun a m => h a (.inr m)⟩,
      fun ⟨f,g⟩ a m => m.elim (fun ⟨v,b⟩ => f v a b) (g a)⟩
  induction es with
  | nil => simp [h,summarize,Provides]
  | cons e es ih =>
    rw [h] at ih ⊢
    simp only [Provides,List.forall_mem_cons] at ih ⊢
    refine Iff.trans ?_ (and_congr_right' ih)
    cases e with
    | fixed => simp [summarize,and_left_comm]
    | input =>
      simp only [summarize,true_implies]
      exact ⟨fun ⟨a,b⟩ => ⟨a,fun _ => a,b⟩,fun ⟨a,_,b⟩ => ⟨a,b⟩⟩

/-- 'a → list ('a | fixed). The same 'a is used in both positions.
    Recover every possible actual element type by widening the input. -/
theorem generalized (es : List (Element α)) (used : (summarize es).copies = true)
    (x y : Ty α) :
    Provides es x y ↔
      ∃ a, Sub x a ∧ y = join a (fun t => t ∈ (summarize es).fixed) := by
  rw [← principal]
  constructor
  · intro ok
    exact ⟨y,fun t v => ok t (.inl ⟨used,v⟩),funext fun t => propext
      ⟨fun m => .inl m,fun m => m.elim id (fun h => ok t (.inr h))⟩⟩
  · rintro ⟨a,h,rfl⟩ t (⟨_,m⟩|m)
    · exact .inl (h t m)
    · exact .inr m

def Summary.apply (q : Summary α) (xs : List α) :=
  if q.copies then xs ++ q.fixed else q.fixed

theorem apply_exact (es : List (Element α)) (xs y) :
    (∀ a ∈ (summarize es).apply xs, y a) ↔ Provides es (fun a => a ∈ xs) y := by
  rw [← principal]
  unfold Summary.apply Summary.lower Sub
  cases (summarize es).copies <;> simp

structure Weak (α : Type) where
  center : Nat
  lo : List α
  deriving Repr, DecidableEq

def bind (es : List (Element α)) (xs : List α) (i : Nat) : Weak α :=
  ⟨i,(summarize es).apply xs⟩

def Weak.interval (w : Weak α) : Interval α := ⟨w.center,w.lo,[]⟩

/-- All later demands on a computed value read the same center. -/
def Weak.use (w : Weak α) (ds : List (Ty α → Prop)) (s : Env α) :=
  w.interval.Holds s ∧ ∀ d ∈ ds, d (s w.center)

theorem shared (es : List (Element α)) (xs i ds) :
    (∃ s, (bind es xs i).use ds s) ↔
      ∃ y, Provides es (fun a => a ∈ xs) y ∧ ∀ d ∈ ds, d y := by
  constructor
  · rintro ⟨s,h,ok⟩
    exact ⟨s i,(apply_exact ..).mp h.1,ok⟩
  · rintro ⟨y,h,ok⟩
    exact ⟨fun _ => y,⟨(apply_exact ..).mpr h,fun _ _ => rfl⟩,ok⟩

theorem same_use {w : Weak α} {x y : Ty α} {s} (ok : w.use [(· = x),(· = y)] s) :
    x = y := (ok.2 _ (.head _)).symm.trans (ok.2 _ (.tail _ (.head _)))

/-- Compile the very same sites to one invariant parameter. Weak
    identity belongs to the binding, not to the individual elements. -/
def pending (owner site center : Nat) (es : List (Element Boundary.Ground))
    (x : Boundary.Ground) : Boundary.Pending 1 :=
  ⟨⟨.listLiteral owner,site,es.map fun e => ⟨0,match e with
    | .input pos => ⟨pos,x⟩
    | .fixed pos a => ⟨pos,a⟩⟩⟩,fun _ => center⟩

theorem shared_target (owner site center es x t) (arg) :
    (pending owner site center es x).expected t arg = t center := rfl

/-- Source order and repetitions remain available to the cast checker.
    Forgetting those details yields exactly the inferred lower bound. -/
theorem originals (owner site center es x a) :
    a ∈ (pending owner site center es x).source.sourcesFor 0 ↔
      a ∈ (summarize es).apply [x] := by
  induction es with
  | nil => simp [pending,Yulang.NominalConstructions.Construction.sourcesFor,summarize,Summary.apply]
  | cons e es ih =>
    cases e <;>
      simp only [pending,Yulang.NominalConstructions.Construction.sourcesFor,
        List.map_cons,List.filterMap_cons,↓reduceIte, List.mem_cons] at ih ⊢ <;>
      rw [ih] <;> cases h : (summarize es).copies <;>
      simp [summarize,Summary.apply,h,or_left_comm]

end Fresh.Interval.UnionFlow.OpenFlow.Builder
