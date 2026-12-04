import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Registry628

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122

theorem closed_default_iff (f : Document) (r : RoleDecl) :
    typeDefaultFits f r = true ↔ ClosedDefault f r := by
  unfold typeDefaultFits ClosedDefault
  cases ha : r.assoc with
  | none => simp
  | some entry =>
    obtain ⟨n,defTy⟩ := entry
    cases defTy with
    | none => simp
    | some ty =>
      simp only [Option.some.injEq,Prod.mk.injEq]
      constructor
      · intro h m t ⟨_,et⟩
        subst t
        cases en : enumAt f ty with
        | none => simp [en] at h
        | some e =>
          obtain ⟨j,tag⟩ := e
          exact ⟨j,tag,(enum_lookup_iff f ty tag j).mp en⟩
      · intro h
        obtain ⟨j,tag,h⟩ := h n ty ⟨rfl,rfl⟩
        rw [(enum_lookup_iff f ty tag j).mpr h]
        rfl

theorem literal_default_iff (r : RoleDecl) :
    bodyDefaultFits r = true ↔ LiteralDefault r := by
  unfold bodyDefaultFits LiteralDefault
  cases h : r.defaultBody with
  | none => simp
  | some v =>
    obtain ⟨m,b⟩ := v
    cases b <;> simp

theorem completed_type_is_written_choice {f : Document} {ri ii : Nat} {r : RoleDecl}
    {d : ImplDecl} {m : String} {dt : Option String} {e : TypeEvidence}
    (assoc : r.assoc = some (m,dt)) :
    effectiveType f ri ii r d = some e ↔ WrittenTypeChoice f ri ii r d m e := by
  constructor
  · intro run
    unfold effectiveType at run
    simp only [assoc,Option.bind_eq_bind,Option.bind_some] at run
    split at run
    · contradiction
    · rename_i gate
      have fit : typeDefaultFits f r = true := by cases b : typeDefaultFits f r <;> simp_all
      have closed := (closed_default_iff f r).mp fit
      split at run
      · rename_i n ty eq
        split at run
        · contradiction
        · rename_i wrong
          have same : n = m := by
            have bad : (n != m) = false := by cases h : (n != m) <;> simp_all
            exact bne_eq_false_iff_eq.mp bad
          simp only [Option.bind_eq_some_iff] at run
          obtain ⟨⟨i,t⟩,row,h⟩ := run
          have own : (⟨ty,t,i,⟨ii,implAssocOrigin f ii d n ty,false⟩⟩ : TypeEvidence) = e :=
            Option.some.inj h
          subst e
          subst n
          exact ⟨closed,(enum_lookup_iff f ty t i).mp row,Or.inl ⟨dt,assoc,eq,rfl⟩⟩
      · rename_i noneOut
        simp only [Option.bind_eq_some_iff] at run
        obtain ⟨ty,hTy,⟨i,t⟩,row,h⟩ := run
        have own : (⟨ty,t,i,⟨ri,roleAssocOrigin f ri r m ty,true⟩⟩ : TypeEvidence) = e :=
          Option.some.inj h
        subst e
        exact ⟨closed,(enum_lookup_iff f ty t i).mp row,Or.inr ⟨hTy ▸ assoc,noneOut,rfl⟩⟩
      · contradiction
  · rintro ⟨closed,written,case⟩
    have fit := (closed_default_iff f r).mpr closed
    have row := (enum_lookup_iff f e.nominal e.tag e.enumRow).mpr written
    rcases case with ⟨defTy,_,impl,whereFrom⟩ | ⟨defWritten,impl,whereFrom⟩
    · unfold effectiveType
      simp only [assoc,fit,impl,row,Option.bind_eq_bind,Option.bind_some,
        Bool.not_true,Bool.false_eq_true,ite_false,bne_self_eq_false]
      cases e
      simp_all
    · unfold effectiveType
      simp only [defWritten,fit,impl,row,Option.bind_eq_bind,Option.bind_some,
        Bool.not_true,Bool.false_eq_true,ite_false]
      cases e
      simp_all

theorem completed_method_is_written_choice (f : Document) (ri ii : Nat) (r : RoleDecl)
    (d : ImplDecl) (e : BodyEvidence) :
    effectiveBody f ri ii r d = some e ↔ WrittenBodyChoice f ri ii r d e := by
  constructor
  · intro run
    unfold effectiveBody at run
    split at run
    · contradiction
    · rename_i gate
      have g : (r.returns != "str" || !bodyDefaultFits r) = false := by
        cases b : (r.returns != "str" || !bodyDefaultFits r) <;> simp_all
      obtain ⟨ret,fit⟩ : r.returns = "str" ∧ bodyDefaultFits r = true := by
        simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq,Bool.not_eq_false'] using g
      have lit := (literal_default_iff r).mp fit
      refine ⟨ret,lit,?_⟩
      split at run
      · rename_i m text src
        split at run
        · contradiction
        · rename_i nameGate
          have equal : m = r.method := by
            have b : (m != r.method) = false := by cases h : (m != r.method) <;> simp_all
            exact bne_eq_false_iff_eq.mp b
          cases run
          simp_all
      · rename_i noneOut
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at run
        obtain ⟨⟨m,b⟩,src,out⟩ := run
        cases b with
        | listCtor _ _ => contradiction
        | literal text =>
          have equal := (lit m (.literal text) src).1
          have eq : (⟨text,⟨ri,roleBodyOrigin f ri r m (.literal text),true⟩⟩ : BodyEvidence) = e :=
            Option.some.inj out
          subst e
          exact Or.inr ⟨noneOut,equal ▸ src,by rw [equal]⟩
      · contradiction
  · rintro ⟨ret,lit,case⟩
    have fit := (literal_default_iff r).mpr lit
    rcases case with ⟨impl,origin⟩ | ⟨impl,defBody,origin⟩
    · unfold effectiveBody
      simp only [ret,fit,impl,bne_self_eq_false,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false]
      cases e
      simp_all
    · unfold effectiveBody
      simp only [ret,fit,impl,defBody,bne_self_eq_false,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false]
      cases e
      simp_all

/-- A report cannot attest a default type when this exact name is
explicitly present in the selected impl, regardless of its value. -/
theorem explicit_type_never_uses_default_origin {f : Document} {ri ii : Nat} {r : RoleDecl}
    {d : ImplDecl} {m : String} {e : TypeEvidence}
    (h : WrittenTypeChoice f ri ii r d m e)
    (present : d.assoc ≠ none) : e.origin.isDefault = false := by
  rcases h.2.2 with ⟨_,_,_,s⟩ | ⟨_,absence,_⟩
  · rw [s]
  · exact False.elim (present absence)

theorem explicit_method_never_uses_default_origin {f : Document} {ri ii : Nat} {r : RoleDecl}
    {d : ImplDecl} {e : BodyEvidence}
    (h : WrittenBodyChoice f ri ii r d e)
    (present : d.methodBody ≠ none) : e.origin.isDefault = false := by
  rcases h.2.2 with ⟨_,s⟩ | ⟨absence,_,_⟩
  · rw [s]
  · exact False.elim (present absence)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
