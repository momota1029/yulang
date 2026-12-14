import Fresh.ScriptRowRecords

/-! §3.1, §4.3. Compile the demands on an unknown spread before
    instantiating the receiver. One key needs at most one lookup. -/
namespace Fresh.Effect.ScriptRows.OpenRecord
open Products Records
variable {κ : Type}

/-- One hole per record. The two constructors for a named field put
    it before or after the current expression in evaluation order. -/
inductive Form (κ : Type) where
  | empty
  | input (now : Nat)
  | before (key : κ) (value now : Nat) (rest : Form κ)
  | after (rest : Form κ) (key : κ) (value now : Nat)

def Form.items (base : Products.Layout κ) : Form κ → List (Item κ)
  | .empty => []
  | .input i => [.spread base i]
  | .before k p i e => .named k p i :: e.items base
  | .after e k p i => e.items base ++ [.named k p i]

private theorem count_last (xs : List (Item κ)) (k : κ) (p i : Nat) :
    count (xs ++ [.named k p i]) = count xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih => cases x <;> simp [count, ih]

theorem Form.single (e : Form κ) (base : Products.Layout κ) : count (e.items base) ≤ 1 := by
  induction e <;> simp [items, count_last, count, *]

private theorem fill (xs : List (Item κ)) (h : count xs = 0)
    (base : Products.Layout κ) (e : Form κ) :
    ∃ f, Form.items base f = e.items base ++ xs := by
  induction xs generalizing e with
  | nil => exact ⟨e,by simp⟩
  | cons x _ ih =>
    cases x with
    | spread => simp [count] at h
    | named k p i => simpa [Form.items] using ih h (.after e k p i)

/-- This grammar covers every list accepted by the direct marker test. -/
theorem represent (xs : List (Item κ)) :
    true ∉ flags false xs ↔ ∃ e base, Form.items base e = xs := by
  rw [clean]
  simp only [Bool.toNat_false, Nat.add_zero]
  constructor
  · induction xs with
    | nil => exact fun _ => ⟨.empty,[],rfl⟩
    | cons x xs ih =>
      intro h
      cases x with
      | named k p i =>
        obtain ⟨e,b,eq⟩ := ih h
        exact ⟨.before k p i e,b,by simp [Form.items,eq]⟩
      | spread b i =>
        simp [count] at h
        obtain ⟨e,eq⟩ := fill xs h b (.input i)
        exact ⟨e,b,eq⟩
  · rintro ⟨e,b,rfl⟩
    exact e.single b

inductive Pick where
  | absent
  | fixed (port : Nat)
  | required
  | optional (fallback : Nat)

def Pick.select : Pick → Option Nat → Option Nat
  | .absent, _ => none
  | .fixed i, _ => some i
  | .required, x => x
  | .optional i, x => x.or (some i)

def Pick.orElse (i : Nat) : Pick → Pick
  | .absent => .fixed i
  | .required => .optional i
  | p => p

theorem Pick.last (p : Pick) (i : Nat) (x : Option Nat) :
    (p.orElse i).select x = (p.select x).or (some i) := by
  cases p <;> cases x <;> rfl

variable [DecidableEq κ]

def Form.pick (k : κ) : Form κ → Pick
  | .empty => .absent
  | .input _ => .required
  | .before l i _ e => if l = k then .fixed i else e.pick k
  | .after e l i _ => if l = k then (e.pick k).orElse i else e.pick k

def Form.layout (e : Form κ) (b : Products.Layout κ) := (e.items b).flatMap Item.fields

theorem Form.lookup (e : Form κ) (b : Products.Layout κ) (k : κ) :
    (e.pick k).select (field k b) = field k (e.layout b) := by
  unfold layout
  induction e with
  | empty => rfl
  | input => simp [pick, Pick.select, items, Item.fields]
  | before l _ _ _ ih =>
    by_cases h : l = k
    · simp [pick,items,Item.fields,field,h,Pick.select]
    · simp [pick,items,Item.fields,field,h,ih]
  | after _ l _ _ ih =>
    by_cases h : l = k <;>
      simp [pick,items,Item.fields,Spreads.lookup,field,h,Pick.last,ih]

structure Plan (κ : Type) where
  queries : List (κ × Pick × Nat)
  actions : List Nat

def prepare (e : Form κ) (need : Products.Layout κ) : Plan κ :=
  ⟨need.map (fun (k,j) => (k,e.pick k,j)), (e.items []).map Item.action⟩

def Plan.width (p : Plan κ) (b : Products.Layout κ) :=
  p.queries.all fun (k,q,_) => match q with
    | .absent => false
    | .required => (field k b).isSome
    | _ => true

def Plan.links (p : Plan κ) (b : Products.Layout κ) :=
  p.queries.filterMap fun (k,q,j) =>
    (q.select (field k b)).map fun i => (i,j)

variable (e : Form κ) (need b : Products.Layout κ)

theorem actions : (prepare e need).actions = (e.items b).map Item.action := by
  change (e.items []).map Item.action = _
  induction e <;> simp [Form.items,Item.action, *]

theorem links : (prepare e need).links b = Products.links (e.layout b) need := by
  simp [prepare,Plan.links,Products.links,List.filterMap_map,Function.comp_def,Form.lookup]

theorem width : (prepare e need).width b = Products.accepts (e.layout b) need := by
  apply Bool.eq_iff_iff.mpr
  simp only [prepare,Plan.width,Products.accepts,List.all_eq_true,List.forall_mem_map,
    Prod.forall,← Form.lookup]
  apply forall_congr'
  intro k
  cases e.pick k <;> cases field k b <;> simp [Pick.select]

theorem accepted (g : Graph) (now : Nat) :
    (prepare e need).width b = (Records.compile (e.items b) need g now).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [width, Products.width, Records.accepted, and_iff_right (e.single b)]
  rfl

end Fresh.Effect.ScriptRows.OpenRecord
