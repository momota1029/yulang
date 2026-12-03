import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileGrammar596
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileSound596

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located word)

theorem scope_roles_are_lexical {f : File} (sc : SyntaxScope f) {r : Role}
    (mem : r ∈ roles f) : LexRole r := by
  obtain ⟨row,loc,payload⟩ := List.mem_filterMap.mp mem
  obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp loc
  have good := syntax_scope_checks_original_statement sc idx
  cases k : row.value <;> simp only [k,Option.some.injEq] at payload
  case role d =>
    subst d
    simp only [k,scopedStmt,scopeRole,Bool.and_eq_true_iff] at good
    obtain ⟨⟨⟨⟨hn,hb⟩,hr⟩,hm⟩,ho⟩ := good
    refine ⟨hn,hb,hr,hm,?_⟩
    intro n hit
    rw [hit,beq_iff_eq] at ho
    subst n
    decide
  all_goals contradiction

theorem scope_enum_tokens_are_lexical {f : File} (sc : SyntaxScope f) {x t : String}
    (h : hasEnum f x t = true) : word x = true ∧ word t = true := by
  obtain ⟨row,mem,eq⟩ := List.any_eq_true.mp h
  obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp mem
  have good := syntax_scope_checks_original_statement sc idx
  change row.value == Stmt.enum x t at eq
  rw [beq_iff_eq] at eq
  simpa only [eq,scopedStmt,Bool.and_eq_true_iff] using good

theorem scope_earlier_recursive_name_is_lexical {f : File} {n : String} {i : Nat}
    (sc : SyntaxScope f) (h : earlierRec f i n = true) :
    word n = true := by
  obtain ⟨row,mem,eq⟩ := List.any_eq_true.mp h
  obtain ⟨j,idx⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take mem)
  have good := syntax_scope_checks_original_statement sc idx
  cases k : row.value <;> simp only [k,beq_iff_eq] at eq
  case recursive d =>
    subst n
    simp only [k,scopedStmt,Bool.and_eq_true_iff] at good
    exact good.1.1.1.1.1
  all_goals contradiction

theorem scope_where_lexical {f : File} {d : Impl} {w : Where}
    (sc : SyntaxScope f) (head : LexHead d.head) (ok : scopedWhere f d w = true) : LexWhere w := by
  have rhs := scoped_where_rhs_is_word sc ok
  simp only [scopedWhere,Bool.and_eq_true_iff,beq_iff_eq] at ok
  obtain ⟨r,mem,eq⟩ := List.any_eq_true.mp ok.2
  have roleOK := (scope_roles_are_lexical sc mem).1
  rw [Bool.and_eq_true_iff,beq_iff_eq,beq_iff_eq] at eq
  have a : word w.inputBinder = true := by
    cases hd : d.head with
    | named _ => simp [hd] at ok
    | list v =>
      simp only [hd,Bool.and_eq_true_iff,beq_iff_eq] at ok
      rw [ok.1.1.1]
      simpa only [hd,LexHead] using head
  refine ⟨a,eq.1 ▸ roleOK,?_,rhs⟩
  rw [ok.1.2]
  decide

theorem scope_impl_tokens_are_lexical {f : File} {row : Located Stmt} {i : Nat} {d : Impl}
    (sc : SyntaxScope f) (atRow : f.rows[i]? = some row)
    (k : row.value = .impl d) : LexImpl d := by
  have good := syntax_scope_checks_original_statement sc atRow
  simp only [k,scopedStmt,scopedImpl,Bool.and_eq_true_iff] at good
  obtain ⟨⟨⟨⟨⟨⟨⟨recv,arg⟩,_⟩,body⟩,hasRole⟩,head⟩,hasWhere⟩,_⟩ := good
  obtain ⟨r,mem,rmatch⟩ := List.any_eq_true.mp hasRole
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at rmatch
  have rlex := scope_roles_are_lexical sc mem
  have hlex : LexHead d.head := by
    cases hd : d.head with
    | named n => exact canonical_enum_name_is_word sc (by simpa [hd] using head)
    | list v => simpa only [hd,LexHead] using head
  refine ⟨rmatch.1.1 ▸ rlex.1,hlex,?_,?_,recv,rmatch.1.2 ▸ rlex.2.2.2.1,arg,body⟩
  · intro w hw
    have wh : scopedWhere f d w = true := by simpa only [hw] using hasWhere
    exact scope_where_lexical sc hlex wh
  · intro o ho
    have rhs := syntax_scope_rhs_has_valid_word sc atRow (k:=.implRhs)
      (v:=o.rhs) (by simp [authoredRhs,k,ho])
    have name : r.out = some o.name := by simpa [ho] using rmatch.2
    exact ⟨rlex.2.2.2.2 _ name,rhs⟩

theorem scope_every_statement_reads {f : File} {row : Located Stmt} {i : Nat}
    (sc : SyntaxScope f) (atRow : f.rows[i]? = some row) : ReadsRow row.value := by
  have good := syntax_scope_checks_original_statement sc atRow
  cases k : row.value with
  | enum n t =>
    simp only [k,scopedStmt,Bool.and_eq_true_iff] at good
    exact scan_enum_row good.1 good.2
  | role d =>
    apply scan_role_row
    apply scope_roles_are_lexical sc
    exact List.mem_filterMap.mpr ⟨row,List.mem_of_getElem? atRow,by simp [k]⟩
  | impl d => exact scan_impl_row (scope_impl_tokens_are_lexical sc atRow k)
  | recursive d =>
    apply scan_rec_row
    simp only [k,scopedStmt,Bool.and_eq_true_iff,beq_iff_eq] at good
    exact ⟨good.1.1.1.1.1,good.1.1.1.1.2,good.1.1.1.2,
      good.1.2.symm ▸ good.1.1.1.1.1,good.2.symm ▸ good.1.1.1.1.2⟩
  | call d =>
    apply scan_call_row
    simp only [k,scopedStmt,Bool.and_eq_true_iff] at good
    refine ⟨good.1.1.1,?_,good.1.1.2⟩
    cases arg : d.operand with
    | variant n t =>
      exact scope_enum_tokens_are_lexical sc (by simpa only [arg] using good.2)
    | recCall n a =>
      exact scope_earlier_recursive_name_is_lexical sc (by simpa only [arg] using good.2)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
