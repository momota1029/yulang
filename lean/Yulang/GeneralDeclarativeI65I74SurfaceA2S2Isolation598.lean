import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Ingress598
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Rows598

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located returned rhsType receiverType itemType RootRow NamedItemRow RecRhsRow)
open S1 S1.File596 S1.Frame597
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)

mutual
  def expressionVariables : Expr → List Nat
    | .variable n => [n]
    | .primitive _ es | .nominal _ es => expressionsVariables es
    | .record _ e d | .join e d => expressionVariables e ++ expressionVariables d
    | .variant _ e => expressionVariables e
  def expressionsVariables : List Expr → List Nat
    | [] => []
    | e :: es => expressionVariables e ++ expressionsVariables es
end

def equationVariables (e : Equation) : List Nat := e.left :: expressionVariables e.right

theorem root_equation_reads_exactly_two_ordinary_coordinates (q : Nat) :
    equationVariables (RootRow q) = [receiverType q,itemType q] := rfl

theorem named_item_equation_marks_the_item_coordinate_without_reading_output (q i : Nat) :
    equationVariables (NamedItemRow q i) = [itemType q] := rfl

theorem recursion_equation_reads_record_rhs_and_return_as_separate_coordinates
    (i : Nat) (r : SurfaceA1Goal570.RecBinder) :
    equationVariables (RecRhsRow i r) = [rhsType i,returned i] := rfl

theorem written_ordinary_equations_do_not_mention_any_reserved_source_variable
    {f : File} {q : Nat} {c : Call} {e : Equation} {slot : Nat}
    (h : BaseEq f q c e) (fresh : notOldInputSlot f q slot) :
    slot ∉ equationVariables e := by
  rcases h with rfl | ⟨_,_,i,_,_,rfl⟩ | ⟨i,r,origin,rfl⟩
  · simp [root_equation_reads_exactly_two_ordinary_coordinates,fresh.1,fresh.2.1]
  · simp [named_item_equation_marks_the_item_coordinate_without_reading_output,fresh.2.1]
  · obtain ⟨ret,rhs⟩ := fresh.2.2 i r origin
    simp [recursion_equation_reads_record_rhs_and_return_as_separate_coordinates,ret,rhs]

theorem written_ordinary_edge_endpoints_are_not_reserved_variables
    {f : File} {q : Nat} {c : Call} {e : Nat × Nat} {slot : Nat}
    (h : BaseInterval f q c e) (fresh : notOldInputSlot f q slot) :
    slot ≠ e.1 ∧ slot ≠ e.2 := by
  rcases h with ⟨i,r,origin,rfl⟩ | ⟨i,r,_,_,_,origin,_,_,eq | eq⟩
  · exact ⟨(fresh.2.2 i r origin).2,(fresh.2.2 i r origin).1⟩
  · rw [eq]
    exact ⟨(fresh.2.2 i r origin).1,fresh.2.1⟩
  · rw [eq]
    exact ⟨fresh.2.1,(fresh.2.2 i r origin).1⟩

theorem every_executable_ordinary_equation_has_a_written_source_origin
    {p : LexicalTransfer} {q : Nat} {s : Located Stmt} {c : Call} {e : Equation}
    (h : e ∈ (makePrefix p q s c).equations) : BaseEq p.file q c e := by
  simp only [Prefix.equations,makePrefix,List.map_cons,List.map_append,
    List.mem_cons,List.mem_append,List.mem_map] at h
  rcases h with h | h | h
  · exact Or.inl h
  · obtain ⟨x,hit,rfl⟩ := h
    obtain ⟨⟨row,i⟩,member,get⟩ := List.mem_filterMap.mp hit
    have atRow := List.mem_zipIdx_iff_getElem?.mp member
    cases hc : c.operand with
    | recCall n a => simp [writtenItem,hc] at get
    | variant n t =>
      cases hr : row.value <;> simp [writtenItem,hc,hr] at get
      obtain ⟨eq,origin⟩ := get
      subst x
      obtain ⟨rfl,rfl⟩ := eq
      exact Or.inr (Or.inl ⟨n,t,i,hc,by simp [atStmt,atRow,hr],rfl⟩)
  · obtain ⟨x,hit,rfl⟩ := h
    obtain ⟨⟨i,r⟩,mem,rfl⟩ := hit
    exact Or.inr (Or.inr ⟨i,r,recursive_scan_has_exact_written_origin.mp mem,rfl⟩)

/-- Actual equation expressions and both edge endpoints avoid every
reserved output variable; this is a syntactic fact, not a statement
about later model values or how to choose a candidate. -/
theorem accepted_original_lowering_has_disjoint_output_and_ordinary_coordinates
    {b : ByteArray} {q : Nat} {p : Prefix} (ok : lowerOriginal b q = some p)
    {r : Reservation} (hr : r ∈ p.reservations) :
    (∀ e ∈ p.equations, r.id ∉ equationVariables e) ∧
    (∀ e ∈ p.edges, r.id ≠ e.1 ∧ r.id ≠ e.2) := by
  obtain ⟨f,s,c,lex,loc,hc,rfl⟩ := lowerOriginal_iff_exact_original_ingress.mp ok
  have call : CallAt f.file q c := by simp [CallAt,atStmt,loc,hc]
  change r ∈ f.children.filterMap (reservationOf f.file) at hr
  rw [(recoverLexicalTransfer_iff_original_reference.mp lex).2.2,
    reservations_match_reference_in_full_source_order] at hr
  have fresh := (reference_reservations_never_use_old_input_and_match_written_site call hr).1
  exact ⟨fun _ e => written_ordinary_equations_do_not_mention_any_reserved_source_variable
    (every_executable_ordinary_equation_has_a_written_source_origin e) fresh,
    fun _ e => written_ordinary_edge_endpoints_are_not_reserved_variables
      ((ordinary_edges_match_written_one_way_recursion_and_item_aliases f q s c _).mp e) fresh⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
