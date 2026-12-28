/-! A spelling can be discarded before lexical lookup only when neither a
selected declaration nor a diagnostic can occur under that spelling. A
non-selected value still shadows outer constructors. The order of visible
entries is local to the use site. The bits cover entries from all scopes. -/
namespace Yulang.NameFilter

variable {Name Key Value Error Bit : Type}

/-- Insertion sets one bit and never clears an earlier one. -/
def mark [DecidableEq Bit] (index : Name → Bit) (names : List Name) (bit : Bit) : Bool :=
  names.any fun n => decide (index n = bit)

theorem covered [DecidableEq Bit] (index : Name → Bit) (names : List Name)
    (n : Name) (h : n ∈ names) : mark index names (index n) = true := by
  exact List.any_eq_true.mpr ⟨n, h, by simp⟩

variable (select : Key → Option Value)

/-- Both a successful selection and a possible ambiguity need a full lookup. -/
def candidate (e : Name × Except Error Key) : Option Name :=
  match e.2 with
  | .error _ => some e.1
  | .ok k => (select k).map fun _ => e.1

def lookup [DecidableEq Name] (name : Name) :
    List (Name × Except Error Key) → Except Error (Option Value)
  | [] => .ok none
  | (n, result) :: rest =>
    if n = name then result.map select else lookup name rest

private theorem miss [DecidableEq Name] (n : Name) (visible : List (Name × Except Error Key))
    (absent : n ∉ visible.filterMap (candidate select)) :
    lookup select n visible = .ok none := by
  induction visible with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨m, result⟩
    rw [lookup]
    split
    · rename_i eq
      subst m
      cases result with
      | error reason => simp [candidate] at absent
      | ok k =>
        cases h : select k with
        | none => simp [Except.map, h]
        | some v => simp [candidate, h] at absent
    · apply ih
      intro mem
      apply absent
      exact List.mem_filterMap.mpr (by
        obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp mem
        exact ⟨a, List.mem_cons_of_mem _ ha, eq⟩)

/-- Coverage can overestimate the visible names. It need not distinguish
hash collisions, aliases, repeated entries or different lexical scopes. -/
theorem filtered_eq_lookup [DecidableEq Name] [DecidableEq Bit]
    (index : Name → Bit) (names : List Name) (n : Name)
    (visible : List (Name × Except Error Key))
    (cover : ∀ m ∈ visible.filterMap (candidate select), m ∈ names) :
    (if mark index names (index n) then lookup select n visible else .ok none) =
      lookup select n visible := by
  split
  · rfl
  · rename_i empty
    exact (miss select n visible (fun h => empty (covered index names n (cover n h)))).symm

end Yulang.NameFilter
