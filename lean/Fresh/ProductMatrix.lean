import Fresh.ProductCoverage
import Fresh.IntegerCoverage

/-! §3b.3–4, §5.2. A column refers to one path in a product.
    An absent field is distinct from every integer and Boolean.
    Each row decides absence separately, using its own default. -/
namespace Fresh.ProductCoverage.Matrix
open IntegerCoverage (Span)
variable {B : Type u}

def ends (s : Span) : List Int := s.lo.toList ++ s.hi.toList.map (· + 1)

def hit (p : Int → Bool) (s : Span) : Bool :=
  s.lo.all p && s.hi.all fun b => !p (b + 1)

theorem hit_iff (s : Span) (x : Int) :
    hit (reached (some x)) s = true ↔ IntegerCoverage.Within s x := by
  rcases s with ⟨_|a, _|b⟩ <;>
    simp [hit, reached, IntegerCoverage.Within, IntegerCoverage.Above, Int.lt_add_one_iff]

def cuts (rows : List B) (spans : B → List Span) :=
  rows.flatMap fun r => (spans r).flatMap ends

theorem uses (rows : List B) (spans : B → List Span) (r : B) (m : r ∈ rows)
    (p q : Int → Bool) (eq : ∀ c ∈ cuts rows spans, p c = q c) :
    (spans r).any (hit p) = (spans r).any (hit q) := by
  have h (s : Span) (hs : s ∈ spans r) (x) (hx : x ∈ ends s) : p x = q x :=
    eq x (List.mem_flatMap.mpr ⟨r,m,List.mem_flatMap.mpr ⟨s,hs,hx⟩⟩)
  have same (s : Span) (hs : s ∈ spans r) : hit p s = hit q s := by
    have he := h s hs
    rcases s with ⟨_|a, _|b⟩ <;> simp [ends] at he
    · rfl
    · simp [hit,he]
    · simp [hit,he]
    · simp [hit,he.1,he.2]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨s,l,t⟩ => ⟨s,l,(same s l).symm.trans t⟩,
    fun ⟨s,l,t⟩ => ⟨s,l,(same s l).trans t⟩⟩

/-- Changes at a shared boundary are batched. A row can be active
    several times because alternatives in one pattern may overlap. -/
def valid (s : Span) := s.lo.all fun a => s.hi.all fun b => decide (a ≤ b)
def starts (x : Int) (s : Span) := valid s && decide (s.lo = some x)
def stops (x : Int) (s : Span) := valid s && decide (s.hi = some (x-1))
def active (x : Int) (s : Span) := hit (reached (some x)) s

private theorem transition (s : Span) (x : Int) :
    (active (x-1) s).toNat + (starts x s).toNat =
    (active x s).toNat + (stops x s).toNat := by
  have separate (P Q : Prop) [Decidable P] [Decidable Q] :
      (if P ∧ Q then 1 else 0 : Nat) = (if P then if Q then 1 else 0 else 0) := by
    by_cases h : P <;> simp [h]
  rcases s with ⟨_|a, _|b⟩ <;>
    simp [active,hit,reached,starts,stops,valid,Bool.toNat,separate]
  all_goals repeat (first | omega | split)

theorem balance (ss : List Span) (x : Int) :
    ss.countP (active (x-1)) + ss.countP (starts x) =
    ss.countP (active x) + ss.countP (stops x) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have eq := transition s x
    simp only [List.countP_cons,Bool.toNat, Bool.cond_eq_ite] at eq ⊢
    omega

theorem selected (ss : List Span) (x : Int) :
    (ss.any (active x)) = true ↔
    ss.countP (stops x) < ss.countP (active (x-1)) + ss.countP (starts x) := by
  rw [balance,Nat.lt_add_left_iff_pos,List.countP_pos_iff]
  simp

inductive Axis (B : Type u) where
  | bits (test : B → Bool → Bool)
  | ranges (spans : B → List Span)
  | pair (left right : Axis B)
  | optional (missing : B → Bool) (present : Axis B)

def Axis.Domain : Axis B → Type
  | .bits _ => Bool
  | .ranges _ => Int
  | .pair a b => a.Domain × b.Domain
  | .optional _ a => Option a.Domain

def Axis.accept : (a : Axis B) → B → a.Domain → Bool
  | .bits test, r, x => test r x
  | .ranges spans, r, x => (spans r).any (hit (reached (some x)))
  | .pair a b, r, x => a.accept r x.1 && b.accept r x.2
  | .optional missing a, r, x => Option.elim x (missing r) (a.accept r)

def Axis.groups : Axis B → List B → List (List B)
  | .bits t, rows => [rows.filter (t · false), rows.filter (t · true)]
  | .ranges spans, rows =>
    (probes (cuts rows spans)).map fun x =>
      rows.filter fun r => (spans r).any (hit (reached x))
  | .pair a b, rows => (a.groups rows).flatMap b.groups
  | .optional missing a, rows => rows.filter missing :: a.groups rows

theorem Axis.split {C : Type} (rows : List B) (rest : B → C → Prop) (a : Axis B) :
    (∀ g ∈ a.groups rows, ∀ y, ∃ r ∈ g, rest r y) ↔ Covers rows a.accept rest := by
  induction a generalizing C rows with
  | bits t =>
    simpa [groups, accept, Subgoals, Covers, Domain] using (ProductCoverage.bits rows t rest).symm
  | ranges spans =>
    simpa [groups, accept, Subgoals, Covers, Domain] using
      (integers rows (cuts rows spans) (fun r p => (spans r).any (hit p)) rest
        (uses rows spans)).symm
  | pair a b ia ib =>
    rw [groups]
    have stage (rs : List B) := ib rs rest
    have both := ia rows (fun r (v : b.Domain × C) => b.accept r v.1 ∧ rest r v.2)
    simp only [List.forall_mem_flatMap,stage,Covers] at *
    rw [show (∀ g ∈ a.groups rows, ∀ x y, ∃ r ∈ g, b.accept r x ∧ rest r y) ↔
        (∀ g ∈ a.groups rows, ∀ p : b.Domain × C, ∃ r ∈ g, b.accept r p.1 ∧ rest r p.2)
        from ⟨fun h g m p => h g m _ _,fun h g m x y => h g m (x,y)⟩,both]
    simp [accept,Domain,Prod.forall,and_assoc]
  | optional miss a ih =>
    rw [groups,List.forall_mem_cons,ih rows rest]
    constructor
    · intro h x y
      cases x with
      | none =>
        obtain ⟨r,m,k⟩ := h.1 y
        exact ⟨r,(List.mem_filter.mp m).1,(List.mem_filter.mp m).2,k⟩
      | some x => exact h.2 x y
    · intro h
      refine ⟨fun y => ?_,fun x => h (some x)⟩
      obtain ⟨r,m,t,k⟩ := h none y
      exact ⟨r,List.mem_filter.mpr ⟨m,t⟩,k⟩

def Input : List (Axis B) → Type
  | [] => Unit
  | a :: as => a.Domain × Input as

def Matches : (as : List (Axis B)) → B → Input as → Prop
  | [], _, _ => True
  | a :: as, r, x => a.accept r x.1 ∧ Matches as r x.2

def check : List (Axis B) → List B → Bool
  | [], rows => !rows.isEmpty
  | a :: as, rows => (a.groups rows).all (check as)

theorem exhaustive (as : List (Axis B)) (rows : List B) :
    check as rows = true ↔ ∀ x, ∃ r ∈ rows, Matches as r x := by
  induction as generalizing rows with
  | nil => cases rows <;> simp [check,Matches,Input]
  | cons a as ih =>
    rw [check,List.all_eq_true]
    simp only [ih]
    rw [Axis.split]
    exact ⟨fun h x => h x.1 x.2,fun h x y => h (x,y)⟩

def unguarded (as : List (Axis B)) (rows : List B) (guarded : B → Bool) :=
  check as (rows.filter fun r => !guarded r)

theorem coverage (as : List (Axis B)) (rows : List B) (guarded : B → Bool) :
    unguarded as rows guarded = true ↔
    ∀ x, ∃ r ∈ rows, guarded r = false ∧ Matches as r x := by
  simp [unguarded,exhaustive,and_assoc]

end Fresh.ProductCoverage.Matrix
