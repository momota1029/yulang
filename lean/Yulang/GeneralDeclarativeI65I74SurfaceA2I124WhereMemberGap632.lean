import Yulang.GeneralDeclarativeI65I74SurfaceA2I124WhereGuards632
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiDecoderTrial631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.MemberGap632

set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

def probeRole (duplicate : Bool) : Role2 :=
  ⟨⟨"Probe",if duplicate then [("out",none),("out",none)] else [("out",none)],
    "probe","str",none⟩,2⟩

def visitRole : Role2 := ⟨⟨"Visit",[("out",none)],"view","str",none⟩,2⟩
def child (named : Bool) : Where2 :=
  ⟨"Probe",[.var "a",.nominal "rose"],if named then some ("out",.outVar "g") else none⟩
def visitImpl (named : Bool) : Impl2 :=
  ⟨"Visit",[.nominal "rose",.list (.var "a")],[child named],
    [("out",.project "a" "out")],some ("view",.string "選ぶ")⟩

def authored (duplicate named : Bool) : Source2 :=
  let f := Fixtures.file true
  let declPrefix := f.decls.take 6 ++ [.role (Fixtures.pairRole false)] ++
     (f.decls.drop 7).take 3 ++ [.impl (Fixtures.pairImpl false)]
  ⟨declPrefix.map Row2.legacy ++ [.role (probeRole duplicate),.role visitRole,.impl (visitImpl named)],
   f.recursion,f.producer,⟨"finalized",.atom "rose" "one","view",.listed "loop" "prepared"⟩⟩

def projection : ProjectionAt := ⟨13,0,"out","a","out"⟩

private theorem probe_written (d n : Bool) :
    MultiRoleWritten (authored d n) "Probe" 11 (probeRole d) :=
  (multiRole_lookup_iff (authored d n) "Probe" 11 (probeRole d)).mp (by cases d <;> cases n <;> decide)

private theorem same_probe {i : Nat} {r : Role2} {n : Bool}
    (h : MultiRoleWritten (authored true n) "Probe" i r) :
    i = 11 ∧ r = probeRole true :=
  Prod.mk.inj (Option.some.inj (((multiRole_lookup_iff _ _ _ _).mpr h).symm.trans
    ((multiRole_lookup_iff _ _ _ _).mpr (probe_written true n))))

/-- The two explicit declarations of the same slot do not provide any
unique written associated-member occurrence. -/
theorem duplicate_probe_has_no_unique_out632 (i : Nat) (df : Option String) :
    ¬ MemberWritten (probeRole true).declaration "out" i df := by
  intro h
  have ha : 0 = i := h.2 0 none rfl
  have hb : 1 = i := h.2 1 none rfl
  omega

/-- This concrete decoded source passes the frozen named-where metadata
guard, but not its written source predicate. The two ordinary inputs
and the distinct generated name are unchanged. -/
theorem duplicate_named_where_guard_gap632 :
    validateWhere (authored true true) (visitImpl true) (child true) = true ∧
    ¬ RawWhereWritten (authored true true) (visitImpl true) (child true) := by
  refine ⟨by decide,?_⟩
  rintro ⟨⟨i,r,hr,_,members⟩,_⟩
  obtain ⟨_,rfl⟩ := same_probe hr
  obtain ⟨k,d,h⟩ := members "out" (.outVar "g") rfl
  exact duplicate_probe_has_no_unique_out632 k d h

/-- No choice of producer, projection, or shapes can make the particular
decoded source with the duplicate named output a complete RawMulti
witness. This lemma does not quantify other spellings of the bytes. -/
theorem duplicate_named_decoded_source_has_no_raw_witness632
    (p : ProjectionAt) (x : RawProducer) (l r : Shape) :
    ¬ RawMulti (authored true true) p x l r := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,details,_,_⟩
  obtain ⟨_,_,_,_,_,ws⟩ := details 13 (visitImpl true) rfl
  exact duplicate_named_where_guard_gap632.2 (ws.2 (child true) (by simp [visitImpl]))

/-- Omitting the explicit named equality does not repair the uniqueness
problem for the holder of the associated projection. -/
theorem duplicate_unnamed_where_no_written_holder632 (ri : Nat) :
    ¬ RawProjectedHolder (authored true false) projection (visitImpl false) 0 (child false) ri := by
  rintro ⟨_,_,⟨r,i,df,hr,hw⟩,_⟩
  obtain ⟨_,rfl⟩ := same_probe hr
  exact duplicate_probe_has_no_unique_out632 i df hw

/-- Isolated per-clause validator refuses the two declarations of the same
named member, without using a reported K2 receipt to choose either. -/
theorem unique_named_guard_rejects_duplicate632 :
    validateWhereUnique632 (authored true true) (visitImpl true) (child true) = false := by
  cases h : validateWhereUnique632 (authored true true) (visitImpl true) (child true)
  · rfl
  · exact False.elim (duplicate_named_where_guard_gap632.2 ((validate_where_unique_exact632 _ _ _).mp h))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.MemberGap632
