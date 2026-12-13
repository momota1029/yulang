import Fresh.UnionOpenBounds

/-! Positive unary applications refer to their own interval variable.
    A demand descends through each occurrence separately. Comparing a
    name never identifies the centers of two different occurrences. -/
namespace Fresh.Interval.UnionFlow.OpenFlow.Named

inductive Head (N : Type) where
  | atom (name : N)
  | app (name : N) (center : Nat)
  deriving DecidableEq, Repr

inductive Need (N : Type) where
  | any
  | atom (name : N)
  | app (name : N) (arg : Need N)
  | both (a b : Need N)
  deriving DecidableEq, Repr

variable {N : Type}

def Meets (s : Env (Head N)) : Need N → Head N → Prop
  | .any, _ => True
  | .atom a, .atom b => a = b
  | .app k d, .app l i => k = l ∧ ∀ v, s i v → Meets s d v
  | .both a b, v => Meets s a v ∧ Meets s b v
  | _, _ => False

abbrev Demands (N : Type) := List (Nat × Need N)

def Requires (ds : Demands N) (s : Env (Head N)) :=
  ∀ x ∈ ds, ∀ v, s x.1 v → Meets s x.2 v

def Typed (p : Problem (Head N)) (ds : Demands N) (s) :=
  Models p s ∧ Requires ds s

theorem weaker {s t : Env (Head N)} (le : ∀ i, Sub (s i) (t i)) (d v) :
    Meets t d v → Meets s d v := by
  induction d generalizing v with
  | any => simp [Meets]
  | atom => cases v <;> simp [Meets]
  | app k d ih =>
    cases v with
    | atom => simp [Meets]
    | app l i => exact fun h => ⟨h.1,fun a m => ih _ (h.2 a (le i a m))⟩
  | both a b ia ib => exact fun h => ⟨ia _ h.1,ib _ h.2⟩

variable [DecidableEq N]

def test (t : Seeds (Head N)) : Need N → Head N → Bool
  | .any, _ => true
  | .atom a, .atom b => decide (a = b)
  | .app k d, .app l i => decide (k = l) && (lower t i).all (test t d)
  | .both a b, v => test t a v && test t b v
  | _, _ => false

theorem test_eq (p : Problem (Head N)) (d v) :
    test (gather p) d v = true ↔ Meets (minimum p) d v := by
  induction d generalizing v <;> cases v <;>
    simp [test,Meets,List.all_eq_true,minimum, *]

def accepts (t : Seeds (Head N)) (ds : Demands N) :=
  ds.all fun x => (lower t x.1).all (test t x.2)

theorem accepts_eq (p : Problem (Head N)) (ds) :
    accepts (gather p) ds = true ↔ Requires ds (minimum p) := by
  simp only [accepts,List.all_eq_true,test_eq,Requires]
  rfl

def infer (p : Problem (Head N)) (ds : Demands N) :=
  let t := gather p
  if check p t && accepts t ds then some t else none

theorem complete (p : Problem (Head N)) (ds) :
    infer p ds = some (gather p) ↔ ∃ s, Typed p ds s := by
  have ok : infer p ds = some (gather p) ↔
      check p (gather p) = true ∧ accepts (gather p) ds = true := by
    rw [← Bool.and_eq_true]
    unfold infer
    dsimp only
    split
    · exact iff_of_true rfl ‹_›
    next h => exact iff_of_false (by simp) h
  rw [ok,accepts_eq]
  constructor
  · rintro ⟨h,r⟩
    exact ⟨_,model h,r⟩
  · rintro ⟨s,h,req⟩
    exact ⟨(accepted ..).mpr ⟨_,h⟩,fun x m v e =>
      weaker (least h) _ _ (req x m v (least h _ _ e))⟩

/-- Exactly all solutions, including assignments strictly above the
    lower bounds. The returned table still stores application centers. -/
theorem principal (p : Problem (Head N)) (ds s) :
    (∃ t, infer p ds = some t ∧ Within p t s ∧ Requires ds s) ↔ Typed p ds s := by
  constructor
  · rintro ⟨t,h,b,req⟩
    unfold infer at h
    dsimp only at h
    split at h <;> try contradiction
    cases h
    exact ⟨(within ..).mp b,req⟩
  · intro h
    exact ⟨_,(complete ..).mpr ⟨_,h⟩,(within ..).mpr h.1,h.2⟩

theorem later (p q : Problem (Head N)) (ds more) :
    infer (extend p q) (ds ++ more) = some (gather (extend p q)) ↔
      ∃ s t, infer p ds = some t ∧ Within p t s ∧ Requires ds s ∧ Typed q more s := by
  rw [complete]
  constructor
  · rintro ⟨s,h,req⟩
    obtain ⟨a,b⟩ := (extend_eq ..).mp h
    obtain ⟨r,l⟩ := List.forall_mem_append.mp req
    exact ⟨s,_,(complete ..).mpr ⟨s,(within ..).mp a,r⟩,a,r,b,l⟩
  · rintro ⟨s,t,h,a,r,b,l⟩
    have m := (principal ..).mp ⟨t,h,a,r⟩
    exact ⟨s,(extend_eq ..).mpr ⟨(within ..).mpr m.1,b⟩,List.forall_mem_append.mpr ⟨r,l⟩⟩

end Fresh.Interval.UnionFlow.OpenFlow.Named
