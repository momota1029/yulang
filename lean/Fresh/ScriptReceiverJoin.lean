import Fresh.ScriptDictionaryDispatch

/-! §6.3, §6.5. A control join preserves a common nominal layout. The
    scalar tags used in a dictionary lookup include both branches.
    The selected fields and actual argument values come from just one. -/
namespace Fresh.Effect.ScriptRows.Prerequisites.ReceiverJoin
open RowEq.Dispatch

def widen (x y : Base) : Option Base :=
  if x.below y then some y else if y.below x then some x else none

theorem widen_exact {x y z : Base} : widen x y = some z ↔ ColumnJoin [x,y] z := by
  rw [column_exact]
  simp only [List.forall_mem_cons]
  simp
  unfold widen
  split
  · rename_i h
    exact ⟨fun eq => by cases eq; exact ⟨.inr rfl,h,Base.refl _⟩,
      fun r => congrArg some (Base.antisymm r.2.2 (by rcases r.1 with eq|eq <;> rw [eq]; exact h; exact Base.refl _))⟩
  · rename_i h
    split
    · rename_i g
      exact ⟨fun eq => by cases eq; exact ⟨.inl rfl,Base.refl _,g⟩,
        fun r => congrArg some (Base.antisymm r.2.1 (by rcases r.1 with eq|eq <;> rw [eq]; exact Base.refl _; exact g))⟩
    · rename_i g
      refine ⟨fun e => by contradiction, ?_⟩
      rintro ⟨rfl|rfl,a,b⟩
      · exact (g b).elim
      · exact (h a).elim

theorem column {xs ys : List Base} {x y z : Base}
    (a : ColumnJoin xs x) (b : ColumnJoin ys y) :
    widen x y = some z ↔ ColumnJoin (xs ++ ys) z := by
  rw [widen_exact]
  unfold ColumnJoin at a b ⊢
  simp only [List.mem_cons,List.not_mem_nil,or_false,List.mem_append,or_and_right,
    exists_or,exists_eq_left,a,b]

-- Both inputs have already been arranged in the same declaration order.
-- There is no choice of field order at a join.
mutual
def merge (bit : Bool) : Receiver → Receiver → Option Receiver
  | .scalar x, .scalar y => some (.scalar (if bit then x else y))
  | .record xs, .record ys => (fields bit xs ys).map Receiver.record
  | _, _ => none

def fields (bit : Bool) : List Receiver → List Receiver → Option (List Receiver)
  | [], [] => some []
  | x :: xs, y :: ys => do return (← merge bit x y) :: (← fields bit xs ys)
  | _, _ => none
end

mutual
def Aligned : Receiver → Receiver → Prop
  | .scalar _, .scalar _ => True
  | .record xs, .record ys => AlignedFields xs ys
  | _, _ => False

def AlignedFields : List Receiver → List Receiver → Prop
  | [], [] => True
  | x :: xs, y :: ys => Aligned x y ∧ AlignedFields xs ys
  | _, _ => False
end

mutual
theorem exact (bit : Bool) (x y z : Receiver) :
    merge bit x y = some z ↔ Aligned x y ∧ z = (if bit then x else y) := by
  cases x <;> cases y
  · cases bit <;> simp [merge,Aligned,eq_comm]
  · simp [merge,Aligned]
  · simp [merge,Aligned]
  · rename_i xs ys
    rw [merge,Option.map_eq_some_iff,Aligned]
    simp only [fields_exact bit xs ys]
    cases bit <;> simp [and_assoc,eq_comm]

theorem fields_exact (bit : Bool) (xs ys zs : List Receiver) :
    fields bit xs ys = some zs ↔ AlignedFields xs ys ∧ zs = (if bit then xs else ys) := by
  cases xs <;> cases ys
  · simp [fields,AlignedFields,eq_comm]
  · simp [fields,AlignedFields]
  · simp [fields,AlignedFields]
  · rename_i x xs y ys
    rw [fields,AlignedFields]
    simp only [bind,Option.bind_eq_some_iff,exact bit x y,fields_exact bit xs ys,
      Option.pure_def,Option.some.injEq]
    cases bit <;> simp [and_assoc,eq_comm]
end

theorem dispatch {r s cs code g ops t} {bit : Bool} {x y z : Receiver}
    (joined : merge bit x y = some z) :
    resolve r s cs code g z = some (ops,t) ↔
      Warranted r s cs code g (if bit then x else y) ops t := by
  rw [(exact bit x y z).mp joined |>.2,RowEq.Dispatch.exact]


-- Only a common representation licenses reading the result as that
-- representation. A common upper bound can still choose a dictionary.
inductive Tag where
  | exact (b : Base)
  | upper (b : Option Base)

def Tag.bound : Tag → Option Base
  | .exact b => some b
  | .upper b => b

def Tag.combine (x y : Tag) : Tag :=
  match x,y with
  | .exact a, .exact b =>
    if a = b then .exact a else .upper (widen a b)
  | _,_ => .upper (do widen (← x.bound) (← y.bound))

theorem Tag.equal {x y : Tag} {b : Base} :
    x.combine y = .exact b ↔ x = .exact b ∧ y = .exact b := by
  cases x <;> cases y <;> simp [combine]
  split
  · rename_i h
    simp [h]
  · rename_i h
    exact ⟨fun e => (nomatch e),fun p => (h (p.1.trans p.2.symm)).elim⟩

theorem Tag.column {xs ys : List Base} {x y : Tag} {a b c : Base}
    (left : x.bound = some a) (right : y.bound = some b)
    (l : ColumnJoin xs a) (r : ColumnJoin ys b) :
    (x.combine y).bound = some c ↔ ColumnJoin (xs ++ ys) c := by
  rw [← ReceiverJoin.column l r]
  cases x <;> cases y <;> simp only [combine,bound,Option.some.injEq] at *
  · subst_vars
    rename_i x y
    by_cases h : x = y
    · subst y; simp [widen,Base.refl]
    · simp [h]
  all_goals simp [left,right]

end Fresh.Effect.ScriptRows.Prerequisites.ReceiverJoin
