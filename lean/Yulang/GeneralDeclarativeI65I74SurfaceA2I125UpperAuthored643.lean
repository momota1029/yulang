import Yulang.GeneralDeclarativeI65I74SurfaceA2I125UpperReplay643

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-- An upper argument is a written recursive use, either direct or in
one of the two inherited wrapper shapes. No retained role or solution
state appears in these constructors. -/
def UpperUseWritten (d : UpperDoc) (f : Source2) (s : Site) : Prop :=
  let mark := fun before c a =>
    RecArgumentWritten f c a ∧ s = I122.slice (d.argumentSite.lo + (before ++ c ++ " ").utf8ByteSize) a
  match d.ordinary with
  | .atom .. => False
  | .direct c a => mark "" c a
  | .listed c a => mark "[" c a
  | .record l c a => mark ("{" ++ l ++ ": ") c a

theorem argument_use_is_written (d : UpperDoc) (f : Source2) (s : Site) :
    argumentUse d f = some s ↔ UpperUseWritten d f s := by
  cases h : d.ordinary with
  | atom n t => simp [argumentUse,UpperUseWritten,recursiveArgument,h]
  | direct c a | listed c a | record _ c a =>
    simp only [argumentUse,UpperUseWritten,h,recursiveArgument,Option.bind_eq_bind,Option.bind_some,
      RecArgumentWritten]
    split
    · rename_i yesMatch
      simp only [yesMatch,Option.some.injEq,true_and]
      exact eq_comm
    · rename_i mismatch
      simp [mismatch]

def UpperNameOpen (f : Source2) (n : String) : Prop :=
  (∀ (j : Nat) (t : String), f.rows[j]? = some (.legacy (.enum n t)) → False) ∧
  (∀ (j : Nat) (r : Role629), f.rows[j]? = some (.legacy (.role r)) → r.name ≠ n) ∧
  (∀ (j : Nat) (r : Role2), f.rows[j]? = some (.role r) → r.declaration.name ≠ n)

theorem upper_name_open_exact (f : Source2) (n : String) :
    (!f.rows.any (reservesUpperName n)) = true ↔ UpperNameOpen f n := by
  rw [Bool.not_eq_true',List.any_eq_false]
  constructor
  · intro no
    exact ⟨fun j t row => by simpa [reservesUpperName] using no _ (source_row_occurs633 row),
      fun j r row => by simpa [reservesUpperName] using no _ (source_row_occurs633 row),
      fun j r row => by simpa [reservesUpperName] using no _ (source_row_occurs633 row)⟩
  · rintro ⟨en,one,two⟩ row h
    obtain ⟨i,atRow⟩ := occurrence_from_mem633 h
    cases row with
    | impl _ => simp [reservesUpperName]
    | role r => simpa [reservesUpperName] using two i r atRow
    | legacy d =>
      cases d with
      | impl _ => simp [reservesUpperName]
      | enum a tag =>
        have ne : a ≠ n := by intro eq; subst a; exact en i tag atRow
        simp [reservesUpperName,ne]
      | role r => simpa [reservesUpperName] using one i r atRow

def ConstructorWritten (d : UpperDoc) (f : Source2) : Prop :=
  match d.form with
  | .field _ => True
  | .companion _ v => UpperNameOpen f v.owner ∧ ∃ i, EnumWritten f.shadow v.inputEnum v.tag i

theorem constructor_written_exact (d : UpperDoc) (f : Source2) :
    nominalConstructionOK d f = true ↔ ConstructorWritten d f := by
  cases h : d.form with
  | field _ => simp [h,nominalConstructionOK,ConstructorWritten]
  | companion c v =>
    have rhs : ((getEnum f.shadow v.inputEnum).map Prod.snd == some v.tag) = true ↔
        ∃ i, EnumWritten f.shadow v.inputEnum v.tag i := by
      constructor
      · intro eq
        obtain ⟨⟨i,t⟩,found,tag⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp eq)
        change t = v.tag at tag
        subst t
        exact ⟨i,(enum_lookup_iff _ _ _ _).mp found⟩
      · rintro ⟨i,eni⟩
        simp [(enum_lookup_iff _ _ _ _).mpr eni]
    simpa only [nominalConstructionOK,ConstructorWritten,h,Bool.and_eq_true,
      upper_name_open_exact,rhs]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
