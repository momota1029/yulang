import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Row600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Head key listKey labelKey)
open GeneralDeclarationPatterns
open GeneralDeclarations

theorem source_enum_has_zero_argument_constructor {f : File} {n : String} {i : Nat}
    (e : EnumAt f n i) : constructors f (key i) = some ⟨[],key i⟩ := by
  obtain ⟨t,atEnum⟩ := e
  have ki : key i - 16 = i := by simp [key]
  have ne : key i ≠ listKey := by simp [key,listKey]
  unfold constructors
  simp [ki,ne,atEnum]

theorem source_list_has_one_argument_constructor (f : File) :
    constructors f listKey = some ⟨[.type],listKey⟩ := by
  simp [constructors]

theorem written_head_fits_source_constructors {f : File} {i : Nat} {h : Head}
    {p : Pattern} (e : WrittenHead f i h p) : WellScoped (constructors f) p := by
  cases h with
  | named n =>
    obtain ⟨j,en,rfl⟩ := e
    exact ⟨⟨_,source_enum_has_zero_argument_constructor en,rfl⟩,True.intro⟩
  | list v =>
    have hp : p = .app listKey [.var (key i)] := e
    subst p
    exact ⟨⟨_,source_list_has_one_argument_constructor f,rfl⟩,True.intro,True.intro⟩

theorem written_piece_fits_source_constructors {f : File} {i : Nat} {t : TypePiece}
    {p : Pattern} (e : WrittenPiece f i t p) : WellScoped (constructors f) p := by
  cases t with
  | named n =>
    obtain ⟨j,en,rfl⟩ := e
    exact ⟨⟨_,source_enum_has_zero_argument_constructor en,rfl⟩,True.intro⟩
  | outVar v =>
    have eq : p = .var (key i + 1) := e
    subst p
    trivial

theorem source_role_has_arity_one_and_only_its_written_output {f : File}
    {n : String} {i : Nat} {r : Role} (e : RoleAt f n i r) :
    (roleCatalogue f (key i)).arity = 1 ∧ ∀ field,
      (roleCatalogue f (key i)).assoc field =
        if r.out.map labelKey = some field then some none else none := by
  have ki : key i - 16 = i := by simp [key]
  constructor
  · simp [roleCatalogue,ki,e.1]
  · intro field
    unfold roleCatalogue
    simp only [ki,e.1]
    rfl

theorem written_declaration_has_actual_source_signature {f : File} {i : Nat}
    {s : Span} {d : Impl} {x : Declaration} (w : WrittenDeclaration f i s d x) :
    x.Signature (roleCatalogue f) := by
  obtain ⟨j,r,h,role,_,ho,xr,_,xh,_,wh,wa⟩ := w
  obtain ⟨arity,assoc⟩ := source_role_has_arity_one_and_only_its_written_output role
  refine ⟨by simp [xh,xr,arity],?_,?_,?_⟩
  · intro e mem
    cases he : d.output with
    | none =>
      rw [WrittenAssociated, he] at wa
      simp [wa] at mem
    | some o =>
      rw [WrittenAssociated,he] at wa
      obtain ⟨ee,es,en,_,_⟩ := wa
      have eq : e = ee := by simpa [es] using mem
      refine ⟨none,?_⟩
      simp [xr,assoc,ho,he,eq,en]
  · intro name body declared
    rw [xr,assoc,ho] at declared
    cases he : d.output with
    | none => simp [he] at declared
    | some o =>
      rw [WrittenAssociated,he] at wa
      obtain ⟨e,es,en,_,_⟩ := wa
      simp [he] at declared
      exact Or.inl ⟨e,by simp [es],en.trans declared.1⟩
  · intro c mem
    cases hw : d.whereClause with
    | none =>
      rw [WrittenWhere,hw] at wh
      simp [wh.1] at mem
    | some w =>
      rw [WrittenWhere,hw] at wh
      obtain ⟨k,rr,cc,ee,roleW,outW,cs,cr,ca,_,outs,en,_,_,_⟩ := wh
      have eq : c = cc := by simpa [cs] using mem
      subst c
      obtain ⟨arityW,assocW⟩ := source_role_has_arity_one_and_only_its_written_output roleW
      refine ⟨by simp [cr,ca,arityW],?_⟩
      intro e em
      have eeq : e = ee := by simpa [outs] using em
      exact ⟨none,by simp [cr,assocW,outW,eeq,en]⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
