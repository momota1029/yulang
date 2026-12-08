import Goal.CastExtension

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GroundCheck

open CastExtension

private def labels {p : Polarity} : RecordTy Empty p → List Nat
  | .nil => []
  | .cons label _ tail => label :: labels tail

private theorem foundLabel {p : Polarity} (fields : RecordTy Empty p) (label : Nat)
    (type : Ty Empty p) (found : fieldAt fields label = some type) :
    label ∈ labels fields := by
  revert label type
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ fields =>
      ∀ label type, fieldAt fields label = some type → label ∈ labels fields) (t := fields)
  all_goals try (intros; exact True.intro)
  case nil => intro _ _ _ held; simp [fieldAt] at held
  case cons =>
    intro mode key value tail _ ih label type held
    by_cases same : key = label
    · subst key
      exact List.mem_cons_self
    · have rest := ih label type (by simpa [fieldAt,same] using held)
      exact List.mem_cons_of_mem _ rest

private def FieldFits (p : RecordTy Empty .producer) (d : RecordTy Empty .demand) : Prop :=
  ∀ label required, fieldAt d label = some required →
    ∃ actual, fieldAt p label = some actual ∧ Accepts CastTable.empty actual required

private theorem record_iff (p : RecordTy Empty .producer) (d : RecordTy Empty .demand) :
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

private theorem arrow_iff (pIn : Demand) (pOut : MonoTy) (dIn : MonoTy) (dOut : Demand) :
    Accepts CastTable.empty (.arrow pIn pOut) (.arrow dIn dOut) ↔
      Accepts CastTable.empty dIn pIn ∧ Accepts CastTable.empty pOut dOut :=
  ⟨fun full => ⟨erase_depth_result pIn pOut dIn dOut full,
      FunctionOrder.arrow_output _ _ _ _ _ full⟩,
    fun ⟨i,o⟩ => FunctionOrder.arrow_accepts_intro _ _ _ _ _ i o⟩

mutual
  def nodeCount {α : Type} {p : Polarity} : Ty α p → Nat
    | .arrow d r => 1+nodeCount d+nodeCount r
    | .union a b => 1+nodeCount a+nodeCount b
    | .inter a b => 1+nodeCount a+nodeCount b
    | .record f => 1+fieldCount f
    | _ => 1

  def fieldCount {α : Type} {p : Polarity} : RecordTy α p → Nat
    | .nil => 1
    | .cons _ field rest => 1+nodeCount field+fieldCount rest
end

private theorem fieldNodeCount {p : Polarity} (fields : RecordTy Empty p) (label : Nat)
    (type : Ty Empty p) (found : fieldAt fields label = some type) :
    nodeCount type < fieldCount fields := by
  revert label type
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ f => ∀ label type, fieldAt f label = some type →
      nodeCount type < fieldCount f) (t := fields)
  all_goals try (intros; exact True.intro)
  case nil => intro mode label type h; simp [fieldAt] at h
  case cons =>
    intro mode name fld tail _ ih label type h
    by_cases same : name = label
    · simp [fieldAt,same] at h
      subst type
      simp [fieldCount]
      omega
    · have old := ih _ _ (by simpa [fieldAt,same] using h)
      simp [fieldCount]
      omega

/-- Structural checking of a *closed* demand. The internal counter is a
syntactic recursion bound, not a bound on the size of inferred solutions. -/
def eval : Nat → MonoTy → Demand → Bool
  | 0, _, _ => false
  | fuel+1, p, d =>
    match p,d with
    | .never, _ => true
    | .union a b, _ => eval fuel a d && eval fuel b d
    | _, .any => true
    | _, .inter a b => eval fuel p a && eval fuel p b
    | .int, .int | .bool, .bool | .unit, .unit => true
    | .nominal a, .nominal b => a == b
    | .arrow inP outP, .arrow inD outD =>
      eval fuel inD inP && eval fuel outP outD
    | .record pFields, .record dFields =>
      (labels dFields).all (fun label => match fieldAt dFields label with
        | none => true
        | some required =>
          match fieldAt pFields label with
          | none => false
          | some available => eval fuel available required)
    | _, _ => false

private theorem record_eval_iff (fuel : Nat) (pFields : RecordTy Empty .producer)
    (dFields : RecordTy Empty .demand)
    (ih : ∀ p d, nodeCount p+nodeCount d < fuel →
      (eval fuel p d = true ↔ Accepts CastTable.empty p d))
    (small : fieldCount pFields + fieldCount dFields < fuel) :
    ((labels dFields).all (fun label => match fieldAt dFields label with
        | none => true
        | some required =>
          match fieldAt pFields label with
          | none => false
          | some available => eval fuel available required)) = true ↔
      FieldFits pFields dFields := by
  rw [List.all_eq_true]
  constructor
  · intro all label required isNeeded
    have pass := all label (foundLabel dFields label required isNeeded)
    cases available : fieldAt pFields label with
    | none => simp [isNeeded,available] at pass
    | some haveIt =>
      have pSmall := fieldNodeCount _ _ _ available
      have dSmall := fieldNodeCount _ _ _ isNeeded
      exact ⟨haveIt,rfl,(ih haveIt required (by omega)).mp (by simpa [isNeeded,available] using pass)⟩
  · intro all label _
    cases isNeeded : fieldAt dFields label with
    | none => simp
    | some required =>
      obtain ⟨haveIt,availability,pass⟩ := all label required isNeeded
      have pSmall := fieldNodeCount _ _ _ availability
      have dSmall := fieldNodeCount _ _ _ isNeeded
      simp [availability,(ih haveIt required (by omega)).mpr pass]

private theorem reject_at_zero {p : MonoTy} {d : Demand} (q : Probe)
    (required : q.holdsAt CastTable.empty 0 d) (absent : ¬q.holdsAt CastTable.empty 0 p) :
    ¬ Accepts CastTable.empty p d :=
  fun accepts => absent (accepts 0 q required)

theorem eval_correct (fuel : Nat) (p : MonoTy) (d : Demand)
    (adequate : nodeCount p + nodeCount d < fuel) :
    eval fuel p d = true ↔ Accepts CastTable.empty p d := by
  induction fuel generalizing p d with
  | zero => omega
  | succ fuel ih =>
    cases p
    case never => simp only [eval, true_iff]; exact Order.never_accepts_all_demands _ _
    case param impossible => exact nomatch impossible
    case union l r =>
      have left := ih l d (by simp [nodeCount] at adequate; omega)
      have right := ih r d (by simp [nodeCount] at adequate; omega)
      simp only [eval,Bool.and_eq_true,left,right,Order.accepts_union_iff]
    all_goals cases d
    all_goals try (rename_i impossible; exact Empty.elim impossible)
    all_goals try (simp only [eval, true_iff]; exact FunctionOrder.acceptsAny _ _)
    all_goals try
      (have sep (source : MonoTy) (l r : Demand)
           (eq : eval (fuel+1) source (.inter l r) =
             (eval fuel source l && eval fuel source r))
           (size : nodeCount source + nodeCount (.inter l r) < fuel+1) :
           eval (fuel+1) source (.inter l r) = true ↔
             Accepts CastTable.empty source (.inter l r) := by
         rw [eq,Bool.and_eq_true,Order.accepts_inter_iff]
         have s : nodeCount source + (1+nodeCount l+nodeCount r) < fuel+1 := size
         exact and_congr (ih source l (by omega)) (ih source r (by omega))
       apply sep
       · rfl
       · assumption)
    case arrow.arrow pIn pOut dIn dOut =>
      have size : (1 + @nodeCount Empty .demand pIn + @nodeCount Empty .producer pOut) +
          (1 + @nodeCount Empty .producer dIn + @nodeCount Empty .demand dOut) < fuel+1 := adequate
      have fit : @nodeCount Empty .producer dIn + @nodeCount Empty .demand pIn < fuel := by omega
      have resultSize : @nodeCount Empty .producer pOut + @nodeCount Empty .demand dOut < fuel := by omega
      have domain := ih dIn pIn fit
      have codomain := ih pOut dOut resultSize
      simp only [eval,Bool.and_eq_true,domain,codomain]
      exact (arrow_iff pIn pOut dIn dOut).symm
    case record.record pFields dFields =>
      simp only [eval,record_iff]
      exact record_eval_iff fuel pFields dFields ih (by simp [nodeCount] at adequate; omega)
    case nominal.nominal src dst =>
      simp only [eval,beq_iff_eq]
      constructor
      · intro equal
        subst dst
        intro k q h
        cases k <;> cases q <;> exact h
      · intro h
        simpa [Probe.holdsAt,Probe.step,CastTable.empty] using
          (h 0 (.nominal dst) (Or.inl rfl))
    all_goals try (simp only [eval,true_iff]; intro k q h; cases k <;> cases q <;> exact h)
    all_goals
      simp only [eval,Bool.false_eq_true,false_iff]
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

/-- Exact executable decision for the frozen empty-cast closed demand check. -/
def accepts (p : MonoTy) (d : Demand) : Bool :=
  eval (nodeCount p + nodeCount d + 1) p d

theorem accepts_iff (p : MonoTy) (d : Demand) :
    accepts p d = true ↔ Accepts CastTable.empty p d :=
  eval_correct _ p d (Nat.lt_succ_self _)

end Yulang.Goal.GroundCheck
