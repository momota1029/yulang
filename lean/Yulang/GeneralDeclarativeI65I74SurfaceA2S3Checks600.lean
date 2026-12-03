import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Catalogue600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located Head key listKey labelKey)
open GeneralDeclarationPatterns
open GeneralDeclarations

theorem actual_list_where_is_smaller_even_after_arbitrary_capture (i : Nat) :
    let head : List Pattern := [.app listKey [.var (key i)]]
    let child : List Pattern := [.var (key i)]
    CountsCovered head child ∧ Smaller head child ∧
      ConservativeSmaller head child ∧ StableSmaller head child := by
  dsimp only
  have h := unary_descent listKey (key i)
  have ordinary : Smaller [.app listKey [.var (key i)]] [.var (key i)] := by
    simpa only [substArgs,Pattern.subst] using h Pattern.var
  refine ⟨⟨rfl,rfl⟩,ordinary,?_,h⟩
  exact (checkSmaller_exact _ _).mpr ordinary

structure WhereChecks (f : File) (x : Declaration) : Prop where
  reqIds : (x.requirements.map Clause.id).Nodup
  outsIds : ∀ c ∈ x.requirements, (c.outputs.map Equation.id).Nodup
  binderNames : x.outputNames.Nodup
  produced : x.Produced
  outputOnly : x.OutputOnly
  inputScope : ∀ c ∈ x.requirements,
    ∀ n ∈ variablesArgs (normalizeArgs c.arguments), n ∈ x.inputNames
  outputScope : ∀ c ∈ x.requirements, ∀ e ∈ c.outputs,
    ∀ n ∈ e.rhs.variables, n ∈ x.inputNames ∨ n ∈ x.outputNames
  constructors : ∀ c ∈ x.requirements,
    ArgsWellScoped (S3.constructors f) c.arguments ∧
      ∀ e ∈ c.outputs, WellScoped (S3.constructors f) e.rhs
  descent : ∀ c ∈ x.requirements,
    CountsCovered x.head c.arguments ∧ Smaller x.head c.arguments ∧
      ConservativeSmaller x.head c.arguments ∧ StableSmaller x.head c.arguments

theorem own_where_meets_all_local_checks {f : File} {i : Nat} {s : Span}
    {d : Impl} {x : Declaration} {head : Pattern}
    (facts : LocalGrammar f d) (headList : x.head = [head])
    (shape : WrittenHead f i d.head head)
    (written : WrittenWhere f i s d x.requirements x.outputBinders) :
    WhereChecks f x := by
  cases hw : d.whereClause with
  | none =>
    rw [WrittenWhere,hw] at written
    obtain ⟨req,binders⟩ := written
    constructor <;> simp [req,binders,Declaration.outputNames,Declaration.Produced,Declaration.OutputOnly]
  | some w =>
    rw [WrittenWhere,hw] at written
    obtain ⟨j,_,cl,eqn,_,_,req,_,args,clOrigin,outs,_,rhs,tyOrigin,binders⟩ := written
    have listShape := facts.whereHead w hw
    rw [listShape] at shape
    have headEq : x.head = [.app listKey [.var (key i)]] := headList.trans (congrArg (fun p => [p]) shape)
    have inputNames : x.inputNames = [key i] := by
      simp [Declaration.inputNames,headEq,variablesArgs,normalizeArgs,normalize,Pattern.variables]
    have varsHead : variablesArgs x.head = [key i] := by
      simp [headEq,variablesArgs,Pattern.variables]
    have varsChild : variablesArgs cl.arguments = [key i] := by
      simp [args,variablesArgs,Pattern.variables]
    have normChild : variablesArgs (normalizeArgs cl.arguments) = [key i] := by
      simp [args,variablesArgs,normalizeArgs,normalize,Pattern.variables]
    have scopedEq := written_piece_fits_source_constructors rhs
    have core : ∀ c ∈ x.requirements,
        CountsCovered x.head c.arguments ∧ Smaller x.head c.arguments ∧
        ConservativeSmaller x.head c.arguments ∧ StableSmaller x.head c.arguments := by
      intro c m
      have hc : c = cl := by simpa [req] using m
      subst c
      simpa [headEq,args] using actual_list_where_is_smaller_even_after_arbitrary_capture i
    constructor
    · simp [req]
    · simp [req,outs]
    · cases h : w.expected <;> simp [Declaration.outputNames,binders,h]
    · cases h : w.expected with
      | named n => simp [Declaration.Produced,binders,h]
      | outVar n =>
        rw [h] at rhs
        have r : eqn.rhs = .var (key i + 1) := rhs
        simp [Declaration.Produced,binders,h,req,outs,r]
    · cases h : w.expected <;>
        simp [Declaration.OutputOnly,Declaration.outputNames,binders,h,varsHead,req,varsChild]
    · simp [req,normChild,inputNames]
    · simp only [req,outs,List.mem_singleton,forall_eq]
      intro name seen
      cases h : w.expected with
      | named n =>
        rw [h] at rhs
        obtain ⟨j,_,he⟩ := rhs
        simp [he,Pattern.variables,variablesArgs] at seen
      | outVar n =>
        rw [h] at rhs
        have r : eqn.rhs = .var (key i+1) := rhs
        right
        simpa [Declaration.outputNames,binders,h,r,Pattern.variables] using seen
    · simpa [req,outs,args,ArgsWellScoped,WellScoped] using scopedEq
    · exact core

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
