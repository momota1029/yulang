import Yulang.GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotChecks581
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereComplete580

/-! C581's original source judgement is recovered without any
authorization from old interpretations or an application result. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581

def sourceClassifier : Classifier := fun f k =>
  if k = listKey then some .standardList
  else if 16 ≤ k then
    match atStmt f (k - 16) with
    | some (.enum n tag) => some (.writtenNullaryEnum (k - 16) n tag)
    | _ => none
  else none

theorem source_classifier_exact (f : File) (k : Nat) (cl : TypeClass) :
    sourceClassifier f k = some cl ↔ WrittenTypeClass f k cl := by
  constructor
  · intro lookup
    unfold sourceClassifier at lookup
    by_cases std : k = listKey
    · rw [ite_eq_left std] at lookup
      subst k
      cases Option.some.inj lookup
      exact .list
    · rw [ite_eq_right std] at lookup
      by_cases large : 16 ≤ k
      · rw [ite_eq_left large] at lookup
        have keyAt : key (k-16) = k := by unfold key; omega
        cases row : atStmt f (k-16) with
        | none => simp [row] at lookup
        | some a =>
          cases a with
          | enum n tag =>
            rw [row] at lookup
            cases Option.some.inj lookup
            rw [←keyAt]
            exact .enum row
          | role => simp [row] at lookup
          | implementation => simp [row] at lookup
          | recursive => simp [row] at lookup
          | invocation => simp [row] at lookup
      · simp [large] at lookup
  · intro written
    cases written with
    | list => simp [sourceClassifier]
    | @enum i n tag actual =>
      have large : 16 ≤ key i := by unfold key; omega
      have index : key i - 16 = i := by unfold key; omega
      simp [sourceClassifier,written_enum_key_ne_list,large,index,show atStmt f i = some (.enum n tag) from actual]

private theorem exact_prefix_uses_its_original_value_operand
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix}
    (ht : ExactTape f q c t) (lp : Lower576.lower t = some p) :
    p = Lower576.fromOrigin f q c p.call.item := by
  rw [Coherence576.lower_exact_tape_read_formula ht] at lp
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp lp
  rfl

theorem actual_where_join_uses_exact_source_types_and_positions
    (f : File) (q : Nat) (c : Call) (x : Receipt) (n tag : String)
    (sc : SyntaxScope f) (ca : CallAt f q c) (orig : Original f q c x)
    (item : c.item.value = .variant n tag) :
    ∃ t p s xs r,
      Emit574.emit f q = some t ∧ ExactTape f q c t ∧
      Lower576.lower t = some p ∧ ExactPrefix f q c t p ∧
      Lower578.lower t = some s ∧ ExactStage f q c p s ∧
      atStages p s = some xs ∧ x ∈ xs ∧ readEnumOperand p = some r ∧
      TypedWhereLink sourceClassifier f q c p x r n tag := by
  obtain ⟨t,xs,em,ht,run,complete⟩ := Complete580.every_actual_source_has_exact_position_readback f q c sc ca
  obtain ⟨p,s,lp,ep,ls,es⟩ := Lower578.exact_lower_of_source sc ca ht
  have stages : atStages p s = some xs := by simpa [read,lp,ls] using run
  have written := ep.exactOccurrence.itemOrigin
  cases how : p.call.item with
  | earlierReturn i name parm arg => simp [how,WrittenItem,item] at written
  | writtenEnum i name tag' =>
    rw [how] at written
    have info : n = name ∧ tag = tag' ∧ EnumAt f i n tag ∧ SourceItem f c.item.value (.inl i) := by
      simpa [WrittenItem,item] using written
    obtain ⟨rfl,rfl,actual,_⟩ := info
    let r : EnumRead := ⟨i,itemType q,1,key i⟩
    have enumRead : readEnumOperand p = some r := by
      have eq := exact_prefix_uses_its_original_value_operand ht lp
      rw [how] at eq
      rw [eq]
      exact written_enum_operand_is_read_from_original_lowering sc written
    have root := (Complete580.first_receiver_of_actual_prefix ht lp).1
    have aligned := lowered_where_and_enum_read_share_the_original_slot ht lp stages
      ((complete x).mpr orig) enumRead
    have listEq := ep.exactOccurrence.listCtor
    refine ⟨t,p,s,xs,r,em,ht,lp,ep,ls,es,stages,(complete x).mpr orig,enumRead,
      ⟨written,listEq,?_,rfl,?_,?_,root,?_,rfl,aligned.1,aligned.2.1⟩⟩
    · rw [listEq]
      exact (source_classifier_exact _ _ _).mpr .list
    · exact (source_classifier_exact _ _ _).mpr (.enum actual)
    · rw [listEq]
      exact (written_enum_key_ne_list i).symm
    · exact (enum_receipt_replays enumRead).2.2.2.2

theorem frozen_source_typed_snapshot_goal_holds : SurfaceSourceTypedSnapshotGoal581 :=
  ⟨sourceClassifier,source_classifier_exact,actual_where_join_uses_exact_source_types_and_positions⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
