import BatchDemand672

namespace Dots.I137.C672

/-- Exact keys are chosen within the fixed adapter and immutable source set.
No collision-free fingerprint or native evidence is postulated here. -/
structure Task (Key : Type) where
  key : Key
  request : Request

variable {Key : Type} [DecidableEq Key]

def ownDemand (key : Key) (task : Task Key) : Bool :=
  decide (task.key = key ∧ task.request = .needNative)

def needed (key : Key) (tasks : List (Task Key)) : Bool :=
  tasks.any (ownDemand key)

def scoreAll (v : Key → Option Bool) (tasks : List (Task Key)) : List (Option Bool) :=
  tasks.map fun t => applyVerdict t.request (v t.key)

def changedAt (v : Key → Option Bool) (key : Key) (b : Option Bool) (j : Key) :=
  if j = key then b else v j

theorem needed_iff (key : Key) (tasks : List (Task Key)) :
    needed key tasks = true ↔ ∃ t ∈ tasks, t.key = key ∧ t.request = .needNative := by
  simp [needed,ownDemand,List.any_eq_true]

theorem exactly_needed_keys_are_sufficient (v w : Key → Option Bool) (tasks : List (Task Key))
    (same : ∀ k, needed k tasks = true → v k = w k) :
    scoreAll v tasks = scoreAll w tasks := by
  apply List.map_congr_left
  intro t mem
  cases h : t.request with
  | done b => simp [applyVerdict]
  | needNative =>
    have e := same t.key ((needed_iff t.key tasks).mpr ⟨t,mem,rfl,h⟩)
    simp [applyVerdict,e]

theorem a_missing_needed_key_can_change_the_result
    (tasks : List (Task Key)) (key : Key) (v : Key → Option Bool)
    (needs : needed key tasks = true) :
    scoreAll (changedAt v key (some true)) tasks ≠
      scoreAll (changedAt v key (some false)) tasks := by
  obtain ⟨t,mem,e,k⟩ := (needed_iff key tasks).mp needs
  intro eq
  have one := List.map_inj_left.mp eq t mem
  simp [changedAt,e,k,applyVerdict] at one

/-- More than sufficiency: any set of observed keys that is sufficient for
all assignments contains each demanded key. -/
theorem minimal_support (tasks : List (Task Key)) (stored : Key → Prop) :
    (∀ (v w : Key → Option Bool), (∀ k, stored k → v k = w k) →
      scoreAll v tasks = scoreAll w tasks) ↔
    (∀ k, needed k tasks = true → stored k) := by
  constructor
  · intro cover key needs
    by_cases yes : stored key
    · exact yes
    · have contradiction := a_missing_needed_key_can_change_the_result tasks key (fun _ => none) needs
      apply False.elim
      apply contradiction
      apply cover
      intro k hk
      have e : k ≠ key := fun eq => yes (eq ▸ hk)
      simp [changedAt,e]
  · intro cover v w agree
    exact exactly_needed_keys_are_sufficient v w tasks (fun k yes => agree k (cover k yes))

def uniqueKeys : List Key → List Key
  | [] => []
  | x::xs =>
    let tail := uniqueKeys xs
    if x ∈ tail then tail else x::tail

theorem unique_mem (k : Key) (xs : List Key) :
    k ∈ uniqueKeys xs ↔ k ∈ xs := by
  induction xs with
  | nil => simp [uniqueKeys]
  | cons x xs ih =>
    unfold uniqueKeys
    dsimp only
    by_cases has : x ∈ uniqueKeys xs
    · simp only [has,ite_true,ih,List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl|mem)
        · exact (ih.mp has)
        · exact mem
    · simp [has,ih]

theorem unique_no_duplicates (xs : List Key) :
    (uniqueKeys xs).Nodup := by
  induction xs with
  | nil => simp [uniqueKeys]
  | cons x xs ih =>
    by_cases has : x ∈ uniqueKeys xs <;> simp [uniqueKeys,has,ih]

def selectedKeys (tasks : List (Task Key)) : List Key :=
  uniqueKeys (tasks.filterMap fun t =>
    match t.request with
    | .done _ => none
    | .needNative => some t.key)

theorem selected_keys_exact (tasks : List (Task Key)) (k : Key) :
    k ∈ selectedKeys tasks ↔ needed k tasks = true := by
  rw [selectedKeys,unique_mem,needed_iff]
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨t,mem,e⟩
    cases h : t.request with
    | done b => simp [h] at e
    | needNative => exact ⟨t,mem,by simpa [h] using e,h⟩
  · rintro ⟨t,mem,e,h⟩
    exact ⟨t,mem,by simp [h,e]⟩

theorem selected_keys_no_duplicate (tasks : List (Task Key)) :
    (selectedKeys tasks).Nodup :=
  unique_no_duplicates _

def readSelected (tasks : List (Task Key)) (read : Key → IO (Option Bool)) :
    IO (List (Key × Option Bool)) :=
  (selectedKeys tasks).mapM (fun k => do let result ← read k; pure (k,result))

#print axioms unique_mem
#print axioms unique_no_duplicates
#print axioms selected_keys_exact
#print axioms selected_keys_no_duplicate
#print axioms needed_iff
#print axioms exactly_needed_keys_are_sufficient
#print axioms a_missing_needed_key_can_change_the_result
#print axioms minimal_support
end Dots.I137.C672
