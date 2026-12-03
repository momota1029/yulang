import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Rows598
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2EdgeOrder598
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Wire598

/-! A change to written associated-result terms does not enter the
pre-write logical projection. Physical spans and exact output receipts
are still checked separately and are not claimed equal. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located Operand returned rhsType itemType RootRow NamedItemRow RecRhsRow labelKey)
open S1 S1.File596 S1.Frame597
open GeneralDeclarativeHead320 (Equation)

inductive OrdinaryShape where
  | literal (name tag : String)
  | recursive (name field : String)
  | other
  deriving DecidableEq

def ordinaryShapeOf (f : File) : List OrdinaryShape :=
  f.rows.map fun a =>
    match a.value with
    | .enum n t => .literal n t
    | .recursive r => .recursive r.name r.field
    | _ => .other

private theorem filterMap_agree {α β : Type} (xs : List α) {g h : α → Option β}
    (same : ∀ a ∈ xs, g a = h a) : xs.filterMap g = xs.filterMap h := by
  induction xs with
  | nil => rfl
  | cons a as hi =>
    simp only [List.filterMap_cons,same a (List.mem_cons_self ..),
      hi (fun x hx => same x (List.mem_cons_of_mem _ hx))]

private theorem flatMap_agree {α β : Type} (xs : List α) {g h : α → List β}
    (same : ∀ a ∈ xs, g a = h a) : xs.flatMap g = xs.flatMap h := by
  induction xs with
  | nil => rfl
  | cons a as hi =>
    simp only [List.flatMap_cons,same a (List.mem_cons_self ..),
      hi (fun x hx => same x (List.mem_cons_of_mem _ hx))]

def recInfo : Option OrdinaryShape → Option (String × String)
  | some (.recursive n k) => some (n,k)
  | _ => none

def shapeRecEq (i : Nat) (field : String) : Equation :=
  ⟨rhsType i,.record (labelKey field) (.variable (returned i)) (.primitive .emptyRecord [])⟩

def namedFromShape (xs : List OrdinaryShape) (q : Nat) : Operand → List Equation
  | .variant n t => (List.range xs.length).filterMap fun i =>
      if xs[i]? == some (.literal n t) then some (NamedItemRow q i) else none
  | .recCall .. => []

def equationsFromShape (xs : List OrdinaryShape) (q : Nat) (op : Operand) : List Equation :=
  RootRow q :: (namedFromShape xs q op ++ (List.range xs.length).filterMap fun i =>
    (recInfo xs[i]?).map (fun a => shapeRecEq i a.2))

def aliasInShape (q i : Nat) (op : Operand) (r : Option (String × String)) : List (Nat × Nat) :=
  match op,r with
  | .recCall n _,some (nm,_) => if nm = n then
      [(returned i,itemType q),(itemType q,returned i)] else []
  | _,_ => []

def edgesFromShape (xs : List OrdinaryShape) (q : Nat) (op : Operand) : List (Nat × Nat) :=
  ((List.range xs.length).filterMap fun i =>
    (recInfo xs[i]?).map fun _ => (rhsType i,returned i)) ++
  ((List.range q).flatMap fun i => aliasInShape q i op (recInfo xs[i]?))

private theorem enum_flag_depends_on_shape (f : File) (i : Nat) (n t : String) :
    ((f.rows[i]?).map Located.value == some (.enum n t)) =
      ((ordinaryShapeOf f)[i]? == some (.literal n t)) := by
  simp only [ordinaryShapeOf,List.getElem?_map]
  cases h : f.rows[i]? with
  | none => rfl
  | some a =>
    apply Bool.eq_iff_iff.mpr
    cases hv : a.value <;> simp [hv]

private theorem rec_info_is_source_derived (f : File) (i : Nat) :
    (I116.authoredRecAt f i).map (fun r => (r.name,r.field)) = recInfo (ordinaryShapeOf f)[i]? := by
  simp only [ordinaryShapeOf,List.getElem?_map]
  cases h : f.rows[i]? with
  | none => simp [I116.authoredRecAt,h,recInfo]
  | some a => cases v : a.value <;> simp [I116.authoredRecAt,h,v,recOf,recInfo]

private theorem named_rows_are_shape_only (f : File) (q : Nat) (c : Call) :
    I116.authoredNamedRows f q c = namedFromShape (ordinaryShapeOf f) q c.operand := by
  cases v : c.operand with
  | recCall n a => simp [namedFromShape,I116.authoredNamedRows,v]
  | variant n t =>
    simp only [I116.authoredNamedRows,namedFromShape,I116.positions,v,ordinaryShapeOf,List.length_map]
    apply filterMap_agree
    intro i _
    rw [enum_flag_depends_on_shape f i n t]
    rfl

theorem independent_written_equations_use_only_the_ordinary_source_shape
    (f : File) (q : Nat) (c : Call) :
    I116.authoredBaseRows f q c = equationsFromShape (ordinaryShapeOf f) q c.operand := by
  rw [I116.authoredBaseRows,equationsFromShape,named_rows_are_shape_only]
  simp only [I116.positions,List.cons.injEq,true_and,List.append_right_inj]
  have lens : (ordinaryShapeOf f).length = f.rows.length := List.length_map ..
  rw [lens]
  apply filterMap_agree
  intro i _
  rw [←rec_info_is_source_derived,Option.map_map]
  rfl

theorem independent_written_edges_use_only_the_ordinary_source_shape
    (f : File) (q : Nat) (c : Call) :
    sourceEdges f q c = edgesFromShape (ordinaryShapeOf f) q c.operand := by
  have lens : (ordinaryShapeOf f).length = f.rows.length := List.length_map ..
  rw [sourceEdges,edgesFromShape,lens]
  have head : ((List.range f.rows.length).filterMap fun i =>
      (I116.authoredRecAt f i).map fun _ => (rhsType i,returned i)) =
      (List.range f.rows.length).filterMap (fun i =>
        (recInfo (ordinaryShapeOf f)[i]?).map fun _ => (rhsType i,returned i)) := by
    apply filterMap_agree
    intro i _
    rw [←rec_info_is_source_derived,Option.map_map]
    rfl
  rw [head]
  congr 1
  apply flatMap_agree
  intro i _
  rw [←rec_info_is_source_derived]
  cases a : I116.authoredRecAt f i <;> cases c.operand <;> simp [aliasInShape]

theorem same_ordinary_source_shape_forces_identical_prewriting_logical_prefix
    {b d : ByteArray} {q : Nat} {x y : Prefix}
    {p r : LexicalTransfer} {s t : Located Stmt} {c a : Call}
    (hx : lowerOriginal b q = some x) (hy : lowerOriginal d q = some y)
    (pRead : recoverLexicalTransfer b = some p) (rRead : recoverLexicalTransfer d = some r)
    (sLoc : p.file.rows[q]? = some s) (tLoc : r.file.rows[q]? = some t)
    (sCall : s.value = .call c) (tCall : t.value = .call a)
    (shape : ordinaryShapeOf p.file = ordinaryShapeOf r.file) (operand : c.operand = a.operand) :
    x.equations = y.equations ∧ x.edges = y.edges ∧
    x.eqAddresses = y.eqAddresses ∧ x.edgeAddresses = y.edgeAddresses ∧
    x.preSteps = [] ∧ y.preSteps = [] := by
  have one : lowerOriginal b q = some (makePrefix p q s c) :=
    lowerOriginal_iff_exact_original_ingress.mpr ⟨p,s,c,pRead,sLoc,sCall,rfl⟩
  have two : lowerOriginal d q = some (makePrefix r q t a) :=
    lowerOriginal_iff_exact_original_ingress.mpr ⟨r,t,a,rRead,tLoc,tCall,rfl⟩
  have xp : x = makePrefix p q s c := Option.some.inj (hx.symm.trans one)
  have yp : y = makePrefix r q t a := Option.some.inj (hy.symm.trans two)
  have callx : CallAt p.file q c := by simp [CallAt,atStmt,sLoc,sCall]
  have cally : CallAt r.file q a := by simp [CallAt,atStmt,tLoc,tCall]
  have eqs : x.equations = y.equations := by
    rw [xp,yp,logical_equations_implement_independent_original_order,
      logical_equations_implement_independent_original_order,
      independent_written_equations_use_only_the_ordinary_source_shape,
      independent_written_equations_use_only_the_ordinary_source_shape,shape,operand]
  have edges : x.edges = y.edges := by
    rw [xp,yp,interval_edges_implement_independent_full_original_order _ _ _ _ callx,
      interval_edges_implement_independent_full_original_order _ _ _ _ cally,
      independent_written_edges_use_only_the_ordinary_source_shape,
      independent_written_edges_use_only_the_ordinary_source_shape,shape,operand]
  have wx := original_lowering_has_the_complete_ordered_raw_wire_and_empty_steps hx
  have wy := original_lowering_has_the_complete_ordered_raw_wire_and_empty_steps hy
  exact ⟨eqs,edges,by rw [wx.2.1,wy.2.1,eqs],by rw [wx.2.2.1,wy.2.2.1,edges],wx.2.2.2,wy.2.2.2⟩


/-- Existence of an ordinary prefix for every authored call uses only
original syntax. This deliberately does not conclude the full frozen
S2 exact-prefix specification, nor any outcome of selecting a method. -/
theorem original_call_alone_produces_the_prewriting_prefix
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (auth : AuthoredFile b f) (call : CallAt f q c) :
    ∃ p : LexicalTransfer, ∃ row : Located Stmt,
      p.file = f ∧ recoverLexicalTransfer b = some p ∧
      p.file.rows[q]? = some row ∧ row.value = .call c ∧
      lowerOriginal b q = some (makePrefix p q row c) := by
  let p : LexicalTransfer := ⟨f,rowFrames f.rows,expectedRawOrder f⟩
  have lex : recoverLexicalTransfer b = some p :=
    recoverLexicalTransfer_iff_original_reference.mpr ⟨auth,rfl,rfl⟩
  unfold CallAt atStmt at call
  cases h : f.rows[q]? with
  | none => simp [h] at call
  | some row =>
    have tag : row.value = .call c := by simpa only [h,Option.map_some,Option.some.injEq] using call
    exact ⟨p,row,rfl,lex,h,tag,
      lowerOriginal_iff_exact_original_ingress.mpr ⟨p,row,c,lex,h,tag,rfl⟩⟩

/-- This theorem is about the logical expression/interval projection.
If a result spelling changes byte widths or source receipts, any raw
certificate describing those physical locations still has to be rebuilt. -/
theorem two_original_files_with_the_same_ordinary_shape_have_the_same_logical_prefix
    {b d : ByteArray} {f g : File} {q : Nat} {c a : Call}
    (hf : AuthoredFile b f) (hg : AuthoredFile d g)
    (cf : CallAt f q c) (cg : CallAt g q a)
    (shape : ordinaryShapeOf f = ordinaryShapeOf g) (op : c.operand = a.operand) :
    ∃ x y, lowerOriginal b q = some x ∧ lowerOriginal d q = some y ∧
      x.equations = y.equations ∧ x.edges = y.edges ∧
      x.eqAddresses = y.eqAddresses ∧ x.edgeAddresses = y.edgeAddresses ∧
      x.preSteps = [] ∧ y.preSteps = [] := by
  obtain ⟨p,s,pf,pr,sl,sc,px⟩ := original_call_alone_produces_the_prewriting_prefix hf cf
  obtain ⟨r,t,rg,rr,tl,tc,ry⟩ := original_call_alone_produces_the_prewriting_prefix hg cg
  exact ⟨_,_,px,ry,
    same_ordinary_source_shape_forces_identical_prewriting_logical_prefix px ry pr rr sl tl sc tc
      (by rw [pf,rg]; exact shape) op⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
