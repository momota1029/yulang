import Std

/-! §3b.4. Split product patterns one field at a time. Rows with
    guards have already been excluded. Each test for an integer leaf
    depends only on comparisons with a lower bound or one past an
    inclusive upper bound. None denotes the region below all cuts. -/
namespace Fresh.ProductCoverage

variable {A C : Type} {B : Type u}

def Covers (rows : List B) (matchesAt : B → A → Bool) (rest : B → C → Prop) :=
  ∀ x y, ∃ row ∈ rows, matchesAt row x ∧ rest row y

def Subgoals (rows : List B) (probes : List A) (test : B → A → Bool) (rest : B → C → Prop) :=
  ∀ a ∈ probes, ∀ y, ∃ row ∈ rows.filter (fun b => test b a), rest row y

theorem split (rows : List B) (probes : List A) (test : B → A → Bool) (rest : B → C → Prop)
    (complete : ∀ x, ∃ a ∈ probes, ∀ b ∈ rows, test b a = test b x) :
    Covers rows test rest ↔ Subgoals rows probes test rest := by
  constructor
  · intro h a _ y
    obtain ⟨b,m,hit,good⟩ := h a y
    exact ⟨b,List.mem_filter.mpr ⟨m,hit⟩,good⟩
  · intro h x y
    obtain ⟨a,mem,eq⟩ := complete x
    obtain ⟨b,m,good⟩ := h a mem y
    obtain ⟨member,hit⟩ := List.mem_filter.mp m
    exact ⟨b,member,(eq b member).symm.trans hit,good⟩

theorem bits (rows : List B) (test : B → Bool → Bool) (rest : B → C → Prop) :
    Covers rows test rest ↔ Subgoals rows [false,true] test rest :=
  split _ _ _ _ fun x => ⟨x,by cases x <;> simp,fun _ _ => rfl⟩

def probes (cuts : List Int) := none :: cuts.map some

def reached (a : Option Int) (c : Int) : Bool :=
  a.any fun x => decide (c ≤ x)

theorem representative (cuts : List Int) (x : Int) :
    ∃ a ∈ probes cuts, ∀ c ∈ cuts, reached a c = decide (c ≤ x) := by
  induction cuts with
  | nil => exact ⟨none,.head _,by simp⟩
  | cons d ds ih =>
    obtain ⟨a,m,eq⟩ := ih
    have old : a ∈ probes (d :: ds) := by
      simp [probes] at m ⊢
      exact m.imp_right Or.inr
    have extend (same : reached a d = decide (d ≤ x)) :
        ∃ a ∈ probes (d :: ds), ∀ c ∈ d :: ds, reached a c = decide (c ≤ x) :=
      ⟨a,old,List.forall_mem_cons.mpr ⟨same,eq⟩⟩
    by_cases le : d ≤ x
    · by_cases enough : reached a d = true
      · exact extend (enough.trans (decide_eq_true le).symm)
      refine ⟨some d,by simp [probes],?_⟩
      intro c mem
      by_cases hit : c ≤ d
      · change decide (c ≤ d) = _
        exact (decide_eq_true hit).trans (decide_eq_true (Int.le_trans hit le)).symm
      have oldcut : c ∈ ds := (List.mem_cons.mp mem).resolve_left
        (fun e => hit (Int.le_of_eq e))
      rw [← eq c oldcut]
      change decide (c ≤ d) = _
      rw [decide_eq_false hit]
      cases a with
      | none => rfl
      | some j =>
        have notLe : ¬ c ≤ j := fun h => enough (decide_eq_true (Int.le_trans
          (Int.le_of_lt (Int.lt_of_not_ge hit)) h))
        exact (decide_eq_false notLe).symm
    · apply extend
      rw [decide_eq_false le]
      cases a with
      | none => rfl
      | some j =>
        have hj : j ∈ ds := by simpa [probes] using m
        have belowX : j ≤ x := of_decide_eq_true
          ((eq j hj).symm.trans (decide_eq_true (Int.le_refl j)))
        exact decide_eq_false (fun h => le (Int.le_trans h belowX))

theorem below (cuts : List Int) : ∃ x : Int, ∀ c ∈ cuts, x < c := by
  induction cuts with
  | nil => exact ⟨0,by simp⟩
  | cons d ds ih =>
    obtain ⟨x,h⟩ := ih
    refine ⟨min (d-1) x,List.forall_mem_cons.mpr ⟨by omega,?_⟩⟩
    intro c m
    have := h c m
    omega

theorem integers (rows : List B) (cuts : List Int)
    (test : B → (Int → Bool) → Bool) (rest : B → C → Prop)
    (uses : ∀ b ∈ rows, ∀ p q, (∀ c ∈ cuts, p c = q c) → test b p = test b q) :
    Covers rows (fun b (x : Int) => test b (reached (some x))) rest ↔
      Subgoals rows (probes cuts) (fun b a => test b (reached a)) rest := by
  constructor
  · intro h a _ y
    obtain ⟨x,eq⟩ : ∃ x, ∀ c ∈ cuts, reached (some x) c = reached a c := by
      cases a with
      | none =>
        obtain ⟨x,small⟩ := below cuts
        exact ⟨x,fun c m => by simp [reached,Int.not_le.mpr (small c m)]⟩
      | some x => exact ⟨x,fun _ _ => rfl⟩
    obtain ⟨b,m,hit,good⟩ := h x y
    exact ⟨b,List.mem_filter.mpr ⟨m,(uses b m _ _ eq).symm.trans hit⟩,good⟩
  · intro h x y
    obtain ⟨a,m,eq⟩ := representative cuts x
    obtain ⟨b,mem,good⟩ := h a m y
    obtain ⟨member,hit⟩ := List.mem_filter.mp mem
    exact ⟨b,member,(uses b member _ (reached (some x)) eq).symm.trans hit,good⟩

end Fresh.ProductCoverage
