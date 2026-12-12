import Fresh.EffectOpenBounds

/-! Carry typed effect occurrences back to the existing act-indexed
    intervals. Both the action and a computed residual can be queried. -/
namespace Fresh.Effect.Branch.Open
open Interval
variable {n : Nat}

def group : List (Entry n) → Groups n
  | [] => .empty
  | e :: es =>
    let k := e.mark.key
    (Groups.one (fun _ => e.mark.weight) ⟨k.parent,e.args,k.op⟩).merge (group es)

theorem group_slot (es : List (Entry n)) (p u) :
    u ∈ (group es).slot p ↔ ∃ e ∈ es,
      e.mark.key.parent = p ∧ (⟨e.args,e.mark.key.op,e.mark.weight⟩ : Occurrence n) = u := by
  induction es with
  | nil => simp [group,Groups.empty]
  | cons e es ih =>
    rw [group]
    simp only [Groups.merge,List.mem_append,ih,Groups.one]
    by_cases h : e.mark.key.parent = p
    · subst p; simp [eq_comm]
    · simp [h,Ne.symm h]

def Eff.parameter (r : Eff n) (rows sig p i w picks) :=
  (group (r.read rows)).parameter sig p i w picks

theorem Eff.parameter_union (l r : Eff n) (rows sig p i w picks) :
    (l.plus r).parameter rows sig p i w picks =
      (l.parameter rows sig p i w picks).merge (r.parameter rows sig p i w picks) := by
  unfold parameter
  rw [read,← Groups.parameter_merge]
  have eq (xs ys : List (Entry n)) :
      (group (xs ++ ys)).slot p = ((group xs).merge (group ys)).slot p := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      simp only [List.cons_append,group,Groups.merge,List.append_assoc] at ih ⊢
      rw [ih]
  simp only [Groups.parameter,eq]

inductive Port (n : Nat) where
  | value (d : Ty)
  | family (row : Eff n) (sig : Signature) (parent index : Nat)
      (weight : Fin n → Int) (picks : Nat → Bool)
  | fixed (a : Parameter)
  | merge (l r : Port n)

def Port.read (names : Names) (a : Assignment n) : Port n → Parameter
  | .value d => window names a.vals d
  | .family r sig p i w picks => r.parameter a.rows sig p i w picks
  | .fixed b => b
  | .merge l r => (l.read names a).merge (r.read names a)

structure Demand (n : Nat) where
  port : Port n
  use : Use

def demands (ds : List (Demand n)) (names a) :=
  ds.flatMap fun d => d.use.generate (d.port.read names a)

def Meets (ds : List (Demand n)) (names a v ρ) :=
  ∀ d ∈ ds, d.use.Valid v ρ (d.port.read names a)

theorem demands_exact (ds : List (Demand n)) (names a v ρ) :
    Center.Satisfies v (demands ds names a) ρ ↔ Meets ds names a v ρ := by
  simp only [Meets,demands,← Use.generate_exact,Center.Satisfies,List.forall_mem_flatMap]

end Fresh.Effect.Branch.Open
