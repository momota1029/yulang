import Fresh.EffectJointClosed
import Fresh.EffectDefaultEffects
import Fresh.EffectPolyRuntime

/-! Predict possible absences directly from the syntax. Bindings in
    the caller may have different types at different instances.
    The presence of a label is independent of those node numbers. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
variable {k : Nat} {le : Order k}

abbrev Form := Shape (Ref 0)
def eraseRow (Δ : Row Form) : Record → Form
  | .empty => .fixed empty
  | .field name _ => .fixed (single name int)
  | .merge l r => .merge (eraseRow Δ l) (eraseRow Δ r)
  | .branch _ l r => .alt (eraseRow Δ l) (eraseRow Δ r)
  | .var x => (Δ x).getD (.fixed empty)
  | .bind x a b => eraseRow (save Δ x (eraseRow Δ a)) b

def Same (a : Form) (b : Shape (Ref k)) :=
  ∀ i, none ∈ a.choices i ↔ none ∈ b.choices i

theorem row_same {Γ Δ Δ' d} {r : Record}
    (ty : r.Types le Γ Δ d)
    (complete : ∀ i t, Δ i = some t → ∃ u, Δ' i = some u ∧ Same u t) :
    Same (eraseRow Δ' r) d := by
  induction r generalizing Δ Δ' d with
  | empty => cases ty; intro i; simp [eraseRow,Shape.fixed_choices,empty]
  | field l =>
    obtain ⟨_,_,rfl⟩ := ty
    intro i
    by_cases h : l = i <;> simp [eraseRow,Shape.fixed_choices,single,h]
  | merge l r il ir =>
    obtain ⟨_,a,_,b,rfl⟩ := ty
    intro i
    simp only [eraseRow,Shape.merged,ne_eq,not_true_eq_false,false_and,false_or,
      il a complete i,ir b complete i]
  | branch _ _ _ il ir =>
    obtain ⟨_,_,_,_,l,_,r,rfl⟩ := ty
    intro i
    simp only [eraseRow,Shape.choices,List.mem_append,il l complete i,ir r complete i]
  | var x =>
    obtain ⟨u,eq,rel⟩ := complete x d ty
    rw [eraseRow,eq]; exact rel
  | bind x a b ia ib =>
    obtain ⟨v,h,t⟩ := ty
    have same := ia h complete
    rw [eraseRow]
    apply ib t
    · intro i d e
      by_cases eq : x = i
      · simp [save,overlay,single,eq] at e ⊢
        exact e ▸ same
      · simp [save,overlay,single,eq] at e ⊢
        exact complete i d e

def shape : Arguments → Form
  | .ordinary (.c xs) => .fixed (fields (names (xs.map (Arg.map fun _ => int))))
  | .ordinary (.direct _) => .fixed empty
  | .explicit row _ _ => eraseRow empty row

theorem same_names {Γ xs ys} (h : Each (ArgType le Γ) xs ys) (i) :
    fields (names (xs.map (Arg.map fun _ => (int : Ref 0)))) i = none ↔
      fields (names ys) i = none := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have same := h.1.1
      have tail := ih h.2
      cases x <;> cases y <;> simp [key] at same
      · exact tail
      · rename_i l _ j _
        subst j
        by_cases eq : l = i
        · simp [Arg.map,names,fields,overlay,single,eq]
        · simpa [Arg.map,names,fields,overlay,single,eq] using tail

theorem shape_same {Γ tag act ps input} {args : Arguments}
    (ty : args.Types le Γ empty tag act) (used : Supplies ps act.view act.call input) :
    Same (shape args) input.src := by
  cases args with
  | ordinary call =>
    cases call with
    | c =>
      obtain ⟨ys,h,rfl⟩ := ty
      obtain ⟨_,rfl⟩ := ordinary_supplies used
      intro i
      simp only [shape,Shape.fixed_choices]
      exact same_names h i
    | direct =>
      obtain ⟨ys,_,rfl⟩ := ty
      have h := (prepare_exact ..).mpr used
      cases ys <;> contradiction
  | explicit row xs direct =>
    obtain ⟨d,h,ys,_,rfl⟩ := ty
    have eq := (prepare_exact ..).mpr used
    have same : input = ⟨d,ys⟩ := by
      cases direct with
      | true => simpa [written,prepare,takeRecord,eq_comm] using eq
      | false =>
        simp only [written,Bool.false_eq_true,↓reduceIte,by_position] at eq
        exact (Stage.ready.inj eq).symm
    subst input
    exact row_same h (fun _ _ bad => by cases bad)

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
