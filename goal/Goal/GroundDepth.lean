import Goal.GroundCheck

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GroundDepth

open CastExtension

/- Constructor depth of a type. Record spines are inspected by label
inside one comparison step, so only their payload depth is charged. -/
mutual
  def height {α : Type} {p : Polarity} (h : (q : Polarity) → α → Nat) : Ty α p → Nat
    | .param i => h p i
    | .arrow d r => 1+max (height h d) (height h r)
    | .union a b => 1+max (height h a) (height h b)
    | .inter a b => 1+max (height h a) (height h b)
    | .record f => 1+rowHeight h f
    | _ => 1
  def rowHeight {α : Type} {p : Polarity} (h : (q : Polarity) → α → Nat) :
      RecordTy α p → Nat
    | .nil => 0
    | .cons _ t tail => max (height h t) (rowHeight h tail)
end

def constantHeight (_p : Polarity) (x : Empty) : Nat := nomatch x

abbrev closedHeight {p : Polarity} := @height Empty p constantHeight
abbrev closedRows {p : Polarity} := @rowHeight Empty p constantHeight

private def FieldFits (p : RecordTy Empty .producer) (d : RecordTy Empty .demand) : Prop :=
  ∀ label required, fieldAt d label = some required →
    ∃ actual, fieldAt p label = some actual ∧ Accepts CastTable.empty actual required

theorem record_iff (p : RecordTy Empty .producer) (d : RecordTy Empty .demand) :
    Accepts CastTable.empty (.record p) (.record d) ↔ FieldFits p d := by
  constructor
  · intro whole label need found
    obtain ⟨actual,available,_⟩ := (holds_field _ _ _ _ _).mp
      (whole 0 (.field label .trivial) ((holds_field _ _ _ _ _).mpr ⟨need,found,triv _ _ _⟩))
    refine ⟨actual,available,?_⟩
    intro k q h
    obtain ⟨read,eq,accepted⟩ := (holds_field _ _ _ _ _).mp
      (whole k (.field label q) ((holds_field _ _ _ _ _).mpr ⟨need,found,h⟩))
    rw [available] at eq
    cases eq
    exact accepted
  · intro fields k q h
    cases q <;> try (cases k <;> exact h)
    case field label obs =>
      obtain ⟨need,has,observed⟩ := (holds_field _ _ _ _ _).mp h
      obtain ⟨actual,fits,pass⟩ := fields label need has
      exact (holds_field _ _ _ _ _).mpr ⟨actual,fits,pass k obs observed⟩

theorem arrow_iff (pIn : Demand) (pOut : MonoTy) (dIn : MonoTy) (dOut : Demand) :
    Accepts CastTable.empty (.arrow pIn pOut) (.arrow dIn dOut) ↔
      Accepts CastTable.empty dIn pIn ∧ Accepts CastTable.empty pOut dOut :=
  ⟨fun full => ⟨erase_depth_result pIn pOut dIn dOut full,
      FunctionOrder.arrow_output _ _ _ _ _ full⟩,
    fun ⟨i,o⟩ => FunctionOrder.arrow_accepts_intro _ _ _ _ _ i o⟩

/-- Every visible field fits within the maximum of its siblings. -/
theorem field_height {p : Polarity} (fields : RecordTy Empty p) (label : Nat)
    (type : Ty Empty p) (found : fieldAt fields label = some type) :
    closedHeight type ≤ closedRows fields := by
  revert label type
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ f => ∀ label type, fieldAt f label = some type →
       closedHeight type ≤ closedRows f) (t := fields)
  all_goals try (intros; exact True.intro)
  case nil => intro mode label type h; simp [fieldAt] at h
  case cons =>
    intro mode name fld tail _ ih label type h
    by_cases same : name = label
    · simp [fieldAt,same] at h
      subst type
      exact Nat.le_max_left _ _
    · have old := ih _ _ (by simpa [fieldAt,same] using h)
      exact Nat.le_trans old (Nat.le_max_right _ _)


private theorem record_eval_iff (fuel : Nat) (pFields : RecordTy Empty .producer)
    (dFields : RecordTy Empty .demand)
    (ih : ∀ p d, closedHeight p+closedHeight d < fuel →
      (GroundCheck.eval fuel p d = true ↔ Accepts CastTable.empty p d))
    (small : closedRows pFields + closedRows dFields < fuel) :
    ((GroundCheck.labels dFields).all (fun label => match fieldAt dFields label with
        | none => true
        | some required =>
          match fieldAt pFields label with
          | none => false
          | some available => GroundCheck.eval fuel available required)) = true ↔
      FieldFits pFields dFields := by
  rw [List.all_eq_true]
  constructor
  · intro all label required isNeeded
    have pass := all label (GroundCheck.foundLabel dFields label required isNeeded)
    cases available : fieldAt pFields label with
    | none => simp [isNeeded,available] at pass
    | some haveIt =>
      have pSmall := field_height _ _ _ available
      have dSmall := field_height _ _ _ isNeeded
      exact ⟨haveIt,rfl,(ih haveIt required (by omega)).mp (by simpa [isNeeded,available] using pass)⟩
  · intro all label _
    cases isNeeded : fieldAt dFields label with
    | none => simp
    | some required =>
      obtain ⟨haveIt,availability,pass⟩ := all label required isNeeded
      have pSmall := field_height _ _ _ availability
      have dSmall := field_height _ _ _ isNeeded
      simp [availability,(ih haveIt required (by omega)).mpr pass]

private theorem reject_at_zero {p : MonoTy} {d : Demand} (q : Probe)
    (required : q.holdsAt CastTable.empty 0 d) (absent : ¬q.holdsAt CastTable.empty 0 p) :
    ¬ Accepts CastTable.empty p d :=
  fun accepts => absent (accepts 0 q required)

theorem eval_exact_at_depth (fuel : Nat) (p : MonoTy) (d : Demand)
    (adequate : closedHeight p + closedHeight d < fuel) :
    GroundCheck.eval fuel p d = true ↔ Accepts CastTable.empty p d := by
  induction fuel generalizing p d with
  | zero => omega
  | succ fuel ih =>
    cases p
    case never => simp only [GroundCheck.eval, true_iff]; exact Order.never_accepts_all_demands _ _
    case param impossible => exact nomatch impossible
    case union l r =>
      have left := ih l d (by simp only [closedHeight,height] at adequate ⊢; omega)
      have right := ih r d (by simp only [closedHeight,height] at adequate ⊢; omega)
      simp only [GroundCheck.eval,Bool.and_eq_true,left,right,Order.accepts_union_iff]
    all_goals cases d
    all_goals try (rename_i impossible; exact Empty.elim impossible)
    all_goals try (simp only [GroundCheck.eval, true_iff]; exact FunctionOrder.acceptsAny _ _)
    all_goals try
      (have sep (source : MonoTy) (l r : Demand)
           (eq : GroundCheck.eval (fuel+1) source (.inter l r) =
             (GroundCheck.eval fuel source l && GroundCheck.eval fuel source r))
           (size : closedHeight source + closedHeight (.inter l r) < fuel+1) :
           GroundCheck.eval (fuel+1) source (.inter l r) = true ↔
             Accepts CastTable.empty source (.inter l r) := by
         rw [eq,Bool.and_eq_true,Order.accepts_inter_iff]
         have s : closedHeight source + (1+max (closedHeight l) (closedHeight r)) < fuel+1 := size
         exact and_congr (ih source l (by omega)) (ih source r (by omega))
       apply sep
       · rfl
       · assumption)
    case arrow.arrow pIn pOut dIn dOut =>
      have size : (1 + max (closedHeight pIn) (closedHeight pOut)) +
          (1 + max (closedHeight dIn) (closedHeight dOut)) < fuel+1 := adequate
      have fit : closedHeight dIn + closedHeight pIn < fuel := by omega
      have resultSize : closedHeight pOut + closedHeight dOut < fuel := by omega
      have domain := ih dIn pIn fit
      have codomain := ih pOut dOut resultSize
      simp only [GroundCheck.eval,Bool.and_eq_true,domain,codomain]
      exact (arrow_iff pIn pOut dIn dOut).symm
    case record.record pFields dFields =>
      simp only [GroundCheck.eval,record_iff]
      exact record_eval_iff fuel pFields dFields ih (by simp only [closedHeight,closedRows,height] at adequate ⊢; omega)
    case nominal.nominal src dst =>
      simp only [GroundCheck.eval,beq_iff_eq]
      constructor
      · intro equal
        subst dst
        intro k q h
        cases k <;> cases q <;> exact h
      · intro h
        simpa [Probe.holdsAt,Probe.step,CastTable.empty] using
          (h 0 (.nominal dst) (Or.inl rfl))
    all_goals try (simp only [GroundCheck.eval,true_iff]; intro k q h; cases k <;> cases q <;> exact h)
    all_goals
      simp only [GroundCheck.eval,Bool.false_eq_true,false_iff]
      first
      | (apply reject_at_zero .int <;> simp [Probe.holdsAt,Probe.step,CastTable.empty] <;> done)
      | (apply reject_at_zero .bool <;> simp [Probe.holdsAt,Probe.step,CastTable.empty] <;> done)
      | (apply reject_at_zero .unit <;> simp [Probe.holdsAt,Probe.step,CastTable.empty] <;> done)
      | (apply reject_at_zero .records <;> simp [Probe.holdsAt,Probe.step] <;> done)
      | (apply reject_at_zero (.call .never .trivial)
         · change True ∧ Probe.holdsAt CastTable.empty 0 _ .trivial
           exact ⟨True.intro,triv CastTable.empty 0 _⟩
         · simp [Probe.holdsAt,Probe.step])
      | (rename_i name
         let id : Nat := name
         apply reject_at_zero (.nominal id)
         · exact Or.inl rfl
         · first
           | (simp [Probe.holdsAt,Probe.step]; done)
           | simp [Probe.holdsAt,Probe.step,CastTable.empty])


end Yulang.Goal.GroundDepth
