import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Checks600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located Head key listKey labelKey)
open GeneralDeclarationPatterns
open GeneralDeclarations

structure AssociatedChecks (f : File) (x : Declaration) : Prop where
  ids : (x.associated.map Equation.id).Nodup
  names : (x.associated.map Equation.name).Nodup
  scope : ∀ e ∈ x.associated, ∀ n ∈ (normalize e.rhs).variables,
    n ∈ x.inputNames ∨ n ∈ x.outputNames
  constructors : ∀ e ∈ x.associated, WellScoped (S3.constructors f) e.rhs

theorem associated_rhs_is_checked_at_its_own_declared_field {f : File} {i : Nat}
    {s : Span} {d : Impl} {x : Declaration} (facts : LocalGrammar f d)
    (wh : WrittenWhere f i s d x.requirements x.outputBinders)
    (wa : WrittenAssociated f i s d x.associated) :
    AssociatedChecks f x := by
  cases h : d.output with
  | none =>
    rw [WrittenAssociated,h] at wa
    constructor <;> simp [wa]
  | some o =>
    rw [WrittenAssociated,h] at wa
    obtain ⟨eqn,assoc,_,rhs,_⟩ := wa
    refine ⟨by simp [assoc],by simp [assoc],?_,?_⟩
    · intro e em name nm
      have eEq : e = eqn := by simpa [assoc] using em
      subst e
      cases ht : o.rhs with
      | named nominal =>
        rw [ht] at rhs
        obtain ⟨j,_,hR⟩ := rhs
        simp [hR,normalize,normalizeArgs,Pattern.variables,variablesArgs] at nm
      | outVar v =>
        have p : eqn.rhs = .var (key i+1) := by simpa only [ht,WrittenPiece] using rhs
        obtain ⟨w,hw,expected⟩ := facts.associatedBinder o v h ht
        rw [WrittenWhere,hw] at wh
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,bs⟩ := wh
        right
        simpa [Declaration.outputNames,bs,expected,p,normalize,Pattern.variables] using nm
    · intro e em
      have eEq : e = eqn := by simpa [assoc] using em
      subst e
      exact written_piece_fits_source_constructors rhs

theorem original_schema_implies_all_declaration_checks {f : File} {i : Nat}
    {s : Span} {d : Impl} {x : Declaration} (sc : SyntaxScope f)
    (loc : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt))
    (w : WrittenDeclaration f i s d x) :
    DeclarationChecked (constructors f) (roleCatalogue f) x := by
  have grammar := grammar_supplies_all_local_names_and_shapes sc (written_impl_is_scoped sc loc)
  have sig := written_declaration_has_actual_source_signature w
  obtain ⟨_,_,p,_,_,_,_,_,head,headWrite,wh,wa⟩ := w
  have ws := own_where_meets_all_local_checks grammar head headWrite wh
  have assoc := associated_rhs_is_checked_at_its_own_declared_field grammar wh wa
  have hc : ArgsWellScoped (constructors f) x.head := by
    rw [head]
    exact ⟨written_head_fits_source_constructors headWrite,True.intro⟩
  exact ⟨sig,⟨ws.reqIds,assoc.ids,assoc.names,ws.binderNames,ws.outsIds⟩,
    ws.produced,ws.outputOnly,⟨ws.inputScope,assoc.scope,ws.outputScope⟩,
    ⟨hc,ws.constructors,assoc.constructors⟩,
    (fun c h => (ws.descent c h).1),(fun c h => (ws.descent c h).2.1),
    (fun c h => (ws.descent c h).2.2.1),(fun c h => (ws.descent c h).2.2.2)⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
