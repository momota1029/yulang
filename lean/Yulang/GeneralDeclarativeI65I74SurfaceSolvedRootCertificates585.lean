import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootSelection585

/-! In this particular output-free written grammar, the existing
declaration guards are certified from the actual S3 metadata and
original rows. This does not certify arbitrary unstaged evidence. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3
open GD1FixedGoal557
open GeneralSourceMetadataBundle291 (SourceBundle registry)
open GeneralSourceMetadataFiniteLookup291 (get)
open GeneralSourceMetadataRoles291 (RoleRow index roleTable)
open GeneralDeclarationPatterns (Constructor Pattern ParameterKind)
open GeneralObservedMetadataOverlay290 (overlay)

private theorem lookup_exists_of_recorded_key {α : Type} (xs : List (Nat × α)) {k : Nat}
    (h : k ∈ xs.map Prod.fst) : ∃ v, get k xs = some v := by
  induction xs with
  | nil => simp at h
  | cons e tail ih =>
    obtain ⟨n,v⟩ := e
    by_cases hit : k = n
    · exact ⟨v,by simp [GeneralSourceMetadataFiniteLookup291.get,hit]⟩
    · obtain ⟨w,hw⟩ := ih (by simpa [hit] using h)
      exact ⟨w,by simp [GeneralSourceMetadataFiniteLookup291.get,hit,hw]⟩

private theorem original_role_key_member
    {f : File} {i : Nat} {n m : String} (r : RoleAt f i n m) :
    key i ∈ originalRoleKeys f := by
  obtain ⟨b,x,sp,body⟩ := r
  obtain ⟨s,loc,tag⟩ := Raw576.original_get_row body
  exact List.mem_filterMap.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr loc,by simp [tag]⟩

theorem written_role_is_named_output_free_and_unary
    {f : File} {b : SourceBundle} {i : Nat} {n m : String}
    (md : ExactMetadata f b) (role : RoleAt f i n m) :
    checkNamedOutputFreeRole558 b (key i) = true ∧ ((registry b).roles (key i)).arity = 1 := by
  have mem : key i ∈ (index b.roles).map Prod.fst := by
    simpa only [index,List.map_map,Function.comp_def,md.roleKeys]
      using original_role_key_member role
  obtain ⟨r,hr⟩ := lookup_exists_of_recorded_key _ mem
  have attached := GeneralSourceMetadataRoles291.indexed hr
  obtain ⟨arity,empty⟩ := md.roleSignatures r attached.1
  simp [checkNamedOutputFreeRole558,hr,empty,registry,roleTable,RoleRow.interpret,arity]

private theorem declared_data_lookup_of_unique_payload
    {α : Type} (deflt : Nat → α) (xs : List (Nat × α)) {k : Nat} {x : α}
    (mem : (k,x) ∈ xs) (unique : ∀ y, (k,y) ∈ xs → y = x) :
    overlay deflt xs k = x := by
  induction xs with
  | nil => simp at mem
  | cons e tl ih =>
    obtain ⟨n,y⟩ := e
    by_cases h : k = n
    · subst n
      exact (by simp only [overlay,ite_true]; exact unique y List.mem_cons_self)
    · have ht : (k,x) ∈ tl := by simpa [h] using mem
      simp only [overlay,ite_eq_right h]
      exact ih ht (fun z hz => unique z (List.mem_cons_of_mem _ hz))

private theorem constructor_shape_tail
    {f : File} {k : Nat} {ps : List ParameterKind}
    (h : (k,ps) ∈ (originalConstructorShapes f).tail) :
    16 ≤ k ∧ ps = [] := by
  obtain ⟨⟨s,j⟩,_,opt⟩ := List.mem_filterMap.mp h
  cases e : s.value <;> simp only [e] at opt <;> try contradiction
  case enum n t =>
    have z : (key j,([] : List ParameterKind)) = (k,ps) := Option.some.inj opt
    obtain ⟨rfl,eq⟩ := Prod.mk.inj z
    exact ⟨Nat.le_add_left _ _,eq.symm⟩

private theorem unique_shape_payload
    {f : File} {k : Nat} {ps qs : List ParameterKind}
    (first : (k,ps) ∈ originalConstructorShapes f)
    (second : (k,qs) ∈ originalConstructorShapes f) : ps = qs := by
  change (k,ps) ∈ (listKey,[ParameterKind.type]) :: (originalConstructorShapes f).tail at first
  change (k,qs) ∈ (listKey,[ParameterKind.type]) :: (originalConstructorShapes f).tail at second
  rcases List.mem_cons.mp first with atTop | inTail
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj atTop
    rcases List.mem_cons.mp second with plus | rest
    · exact (Prod.mk.inj plus).2.symm
    · exact False.elim (by have z := (constructor_shape_tail rest).1; change 16 ≤ 1 at z; omega)
  · rcases List.mem_cons.mp second with plus | rest
    · obtain ⟨rfl,_⟩ := Prod.mk.inj plus
      exact False.elim (by have z := (constructor_shape_tail inTail).1; change 16 ≤ 1 at z; omega)
    · exact (constructor_shape_tail inTail).2.trans (constructor_shape_tail rest).2.symm

private theorem enum_shape_member
    {f : File} {i : Nat} {n : String} (written : DeclTypeAt f i n) :
    (key i,([] : List ParameterKind)) ∈ originalConstructorShapes f := by
  obtain ⟨tag,atE⟩ := written
  obtain ⟨s,loc,e⟩ := Raw576.original_get_row atE
  exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr
    ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr loc,by simp [e]⟩)

theorem shape_metadata_produces_the_checked_constructor
    {f : File} {b : SourceBundle} {k : Nat} {ps : List ParameterKind}
    (md : ExactMetadata f b) (mem : (k,ps) ∈ originalConstructorShapes f)
    (onlyType : ∀ p ∈ ps, p = .type) :
    (registry b).constructors k = some (⟨ps,k⟩ : Constructor) ∧
      checkNamedTypeConstructor558 b k = true := by
  let ct : Constructor := ⟨ps,k⟩
  have de := (List.mem_map (f := fun (x : Nat × List ParameterKind) =>
    (x.1,some (x.1,x.2)))).mpr ⟨(k,ps),mem,rfl⟩
  rw [←md.constructors] at de
  obtain ⟨row,seen,read⟩ := List.mem_map.mp de
  have rk : row.key = k := (Prod.mk.inj read).1
  have rc : row.ctor = some ct := by
    have e := (Prod.mk.inj read).2
    cases z : row.ctor with
    | none => simp [z] at e
    | some other =>
      have ne := Prod.mk.inj (Option.some.inj (by simpa only [z,Option.map_some] using e))
      obtain ⟨kinds,name⟩ := other
      change name = k ∧ kinds = ps at ne
      obtain ⟨rfl,rfl⟩ := ne
      rfl
  have unique :
      ∀ o ∈ b.declared.rows, o.key = k → o.ctor = some ct := by
    intro o ho eq
    have h := (List.mem_map (f := fun r : GeneralSourceMetadataRows291.Row =>
      (r.key,r.ctor.map (fun c => (c.name,c.parameters))))).mpr ⟨o,ho,rfl⟩
    rw [md.constructors] at h
    obtain ⟨⟨n,ks⟩,h,read⟩ := List.mem_map.mp h
    have kn : n = k := (Prod.mk.inj read).1.trans eq
    subst n
    have hk := unique_shape_payload h mem
    subst ks
    have eq' := (Prod.mk.inj read).2
    cases z : o.ctor with
    | none => simp [z] at eq'
    | some x =>
      have xx : (k,ps) = (x.name,x.parameters) := Option.some.inj (by simpa only [z,Option.map_some] using eq')
      obtain ⟨p,n⟩ := x
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj xx
      rfl
  have got : (registry b).constructors k = some ct := by
    change overlay _ (b.declared.rows.map fun o => (o.key,o.ctor)) k = _
    apply declared_data_lookup_of_unique_payload
    · exact List.mem_map.mpr ⟨row,seen,Prod.ext rk rc⟩
    · intro y hy
      obtain ⟨o,ho,hit⟩ := List.mem_map.mp hy
      obtain ⟨keyEq,payload⟩ := Prod.mk.inj hit
      exact payload.symm.trans (unique o ho keyEq)
  refine ⟨got,?_⟩
  have kinds : ct.parameters.all (fun x => decide (x = .type)) = true := by
    exact List.all_eq_true.mpr fun x mem => decide_eq_true (onlyType x mem)
  unfold checkNamedTypeConstructor558
  rw [got]
  simp only [show ct.name = k by rfl,decide_true,kinds,Bool.true_and,
    List.any_eq_true,decide_eq_true_eq]
  exact ⟨row,seen,rk,by rw [rc]; rfl⟩


private theorem named_impl_in_scope_cannot_have_a_written_where
    {f : File} {ord src : Nat} {d : Impl} {n : String}
    (sc : SyntaxScope f) (loc : LookupImpl f ord src d) (named : d.head = .named n) :
    d.prereq = none := by
  obtain ⟨row,idx,tag⟩ := Emit574.registry_entry_source loc
  have mem : (row,src) ∈ f.statements.zipIdx := List.mem_zipIdx_iff_getElem?.mpr idx
  unfold SyntaxScope at sc
  simp only [Bool.and_eq_true_iff] at sc
  have binds := List.all_eq_true.mp sc.1.1.2 (row,src) mem
  change Binds f src row.value = true at binds
  rw [tag] at binds
  simp only [Binds,named,Bool.and_eq_true] at binds
  simpa using binds.1.2.2

private theorem literal_list_child_is_structurally_smaller (k : Nat) :
    GeneralDeclarationPatterns.checkSmaller [.app listKey [.var k]] [.var k] = true := by
  apply (GeneralDeclarationPatterns.checkSmaller_exact _ _).mpr
  simp [GeneralDeclarationPatterns.Smaller,GeneralDeclarationPatterns.counted,
    GeneralDeclarationPatterns.normalizeArgs,GeneralDeclarationPatterns.normalize,
    GeneralDeclarationPatterns.encodeArgs,GeneralDeclarationPatterns.Pattern.encode,
    Roles.argsSize,Roles.argsOccurrences,Roles.Term.size,Roles.Term.occurrences]

open GeneralDeclarationPatterns (normalizeArgs normalize variablesArgs Pattern)

theorem every_written_stage_entry_is_certified
    {f : File} {q ord : Nat} {c : Call} {p : TypedPrefix} {st : Stage} {rg : RegistryReceipt}
    (sc : SyntaxScope f) (es : ExactStage f q c p st)
    (atRow : st.registry[ord]? = some rg) : rg.certified = true := by
  obtain ⟨d,loc,row,_,_⟩ := es.exactRegistry ord rg atRow
  let b := st.bundle
  let decl := rg.declaration
  change RegistryRow f rg.source d decl at row
  have indexed : b.declarations[ord]? = some decl := by
    simp [b,decl,es.bundleDeclarations,atRow]
  have origin : checkOriginalPositiveWire558 b decl (canonicalWire ord decl) = true := by
    simp [checkOriginalPositiveWire558,canonicalWire,indexed]
  obtain ⟨_,⟨role,atRole,roleKey⟩,⟨hd,typed,h⟩,req,assoc,out⟩ := row
  have main := written_role_is_named_output_free_and_unary es.metadata atRole
  rw [←roleKey] at main
  rw [es.exactCertificateFlags ord rg atRow]
  change verifyPositive558 b decl (canonicalWire ord decl) = true
  simp only [verifyPositive558,origin,Bool.true_and]
  cases head : d.head with
  | named n =>
    rw [head] at typed
    obtain ⟨i,marked,eq⟩ := typed
    have nowhere := named_impl_in_scope_cannot_have_a_written_where sc loc head
    unfold RequirementsOf at req
    rw [nowhere] at req
    have kind := shape_metadata_produces_the_checked_constructor es.metadata
      (enum_shape_member marked) (by simp)
    simp [b,checkRawFiniteShell558,checkOutputFreeSignature558,checkOutputFreeLexical558,
      checkOutputFreeBodyArities558,checkWrittenDeclarationDescent558,h,eq,req,assoc,out,
      main.1,main.2,kind.1,kind.2,checkWrittenTypeArgs558,checkWrittenTypePattern558,
      checkPlainArity558,checkPlainArgsArity558]
  | list n =>
    rw [head] at typed
    have headEq : decl.head = [.app listKey [.var (key rg.source)]] := h.trans (congrArg (fun x => [x]) typed)
    have kind := shape_metadata_produces_the_checked_constructor es.metadata
      (show (listKey,[ParameterKind.type]) ∈ originalConstructorShapes f from List.mem_cons_self)
      (by simp)
    cases literal : d.prereq with
    | none =>
      unfold RequirementsOf at req
      rw [literal] at req
      simp [b,checkRawFiniteShell558,checkOutputFreeSignature558,checkOutputFreeLexical558,
        checkOutputFreeBodyArities558,checkWrittenDeclarationDescent558,headEq,req,assoc,out,
        main.1,main.2,kind.1,kind.2,checkWrittenTypeArgs558,checkWrittenTypePattern558,
        checkPlainArity558,checkPlainArgsArity558]
    | some cl =>
      unfold RequirementsOf at req
      rw [literal] at req
      obtain ⟨child,atChild,reqEq⟩ := req
      obtain ⟨method,hasChild⟩ := atChild
      have cMeta := written_role_is_named_output_free_and_unary es.metadata hasChild
      have descent := literal_list_child_is_structurally_smaller (key rg.source)
      simp [b,checkRawFiniteShell558,checkOutputFreeSignature558,checkOutputFreeLexical558,
        checkOutputFreeBodyArities558,checkWrittenDeclarationDescent558,headEq,reqEq,assoc,out,
        main.1,main.2,kind.1,kind.2,cMeta.1,cMeta.2,descent,
        checkWrittenTypeArgs558,checkWrittenTypePattern558,checkPlainArity558,checkPlainArgsArity558,
        GeneralDeclarations.Declaration.inputNames,normalizeArgs,normalize,variablesArgs,
        GeneralDeclarationPatterns.Pattern.variables]

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
