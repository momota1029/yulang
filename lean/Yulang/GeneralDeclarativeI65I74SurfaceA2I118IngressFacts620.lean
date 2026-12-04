import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Child620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Located Span)

theorem projected_statement_is_a_literal_row_read {f : File2} {i : Nat} {s : Stmt} :
    atStmt f.base i = some s ↔ ∃ r, f.rows[i]? = some r ∧ r.value.base = s := by
  unfold atStmt File2.base
  rw [List.getElem?_map]
  cases f.rows[i]? <;> simp

theorem ground_actual_call_restores_both_byte_located_anchors {b : ByteArray} {f : File2}
    {q : Nat} {c : Call} {e : Nat} {item tag : String}
    (canon : Canonical b f) (call : ActualGroundCall f q c e) (shape : c.operand = .variant item tag) :
    ∃ (a o : Located Row),
      f.rows[q]? = some a ∧ a.value.base = .call c ∧ namedAt f item = some e ∧
      f.rows[e]? = some o ∧ o.value.base = .enum item tag := by
  obtain ⟨atC,n,t,operand,atE⟩ := call
  obtain ⟨rfl,rfl⟩ := SurfaceA1Goal570.Operand.variant.inj (operand.symm.trans shape)
  obtain ⟨a,ra,callRow⟩ := projected_statement_is_a_literal_row_read.mp atC
  obtain ⟨o,ro,enumRow⟩ := projected_statement_is_a_literal_row_read.mp atE
  exact ⟨a,o,ra,callRow,canonical_enum_lookup_is_complete canon ⟨_,atE⟩,ro,enumRow⟩

theorem parent_two_clauses_and_spans_are_read_from_their_root 
    {f : File2} {i : Nat} {a : Located Row} {d : Impl} {l r : Where}
    (h : WrittenImplAt f i a d) (left : d.whereClause = some l) (right : a.value.second = some r) :
    readImpl f i = some (a,d) ∧
    a.value.whereSite a.span false = some (l,spanAt a.span (implLead d) (whereText l)) ∧
    a.value.whereSite a.span true = some (r,spanAt a.span (implLead d ++ WhereBefore l) (whereText r)) ∧
    a.value.body a.span d = OriginBodies a d (WhereBefore l ++ WhereBefore r) := by
  refine ⟨read_impl_iff_written_impl.mpr h,?_,?_,?_⟩
  · simp [Row.whereSite,h.2,left]
  · simp [Row.whereSite,h.2,right,left,WhereBefore,implWherePrefix]
  · simp [Row.body,OriginBodies,WhereBefore,implWherePrefix,left,right,String.append_assoc]

theorem authored_parent_output_span_is_the_post_write_rhs {a : Located Row} {d : Impl}
    {l r : Where} (left : d.whereClause = some l) (right : a.value.second = some r) (o : Output) :
    a.value.ordinalOutputSpan a.span d o =
      spanAt a.span (implLead d ++ WhereBefore l ++ WhereBefore r ++ "type " ++ o.name ++ " = ") o.rhs.spell := by
  simp [Row.ordinalOutputSpan,WhereBefore,implWherePrefix,left,right]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
