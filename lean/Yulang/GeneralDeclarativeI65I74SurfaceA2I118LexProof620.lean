import Yulang.GeneralDeclarativeI65I74SurfaceA2I118LexShape620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Located word)
open S1.File596

private theorem scope_row_check {b : ByteArray} {f : File2} {a : Located Row} {i : Nat}
    (hc : Canonical b f) (at' : f.rows[i]? = some a) :
    (match a.value.base with
     | .impl d => syntaxImpl f a.value d
     | .recursive _ => a.value.second.isNone && scopedStmt f.base i a.value.base
     | _ => a.value.second.isNone && scopedStmt f.base i a.value.base) = true := by
  have ok := hc.2.2
  unfold grammar2 at ok
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (a,i) (List.mem_zipIdx_iff_getElem?.mpr at')

private theorem member_projection {f : File2} {a : Located Stmt} (h : a ∈ f.base.rows) :
    ∃ x ∈ f.rows, x.value.base = a.value := by
  obtain ⟨x,mem,eq⟩ := List.mem_map.mp h
  exact ⟨x,mem,congrArg Located.value eq⟩

private theorem canonical_enum_tokens {b : ByteArray} {f : File2} {n t : String}
    (hc : Canonical b f) (seen : hasEnum f.base n t = true) : word n = true ∧ word t = true := by
  obtain ⟨a,mem,hit⟩ := List.any_eq_true.mp seen
  obtain ⟨x,in',src⟩ := member_projection mem
  obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp in'
  have rule := scope_row_check hc at'
  have tag : x.value.base = .enum n t := src.trans (beq_iff_eq.mp hit)
  simp only [tag,scopedStmt,Bool.and_eq_true] at rule
  exact rule.2

private theorem canonical_enum_word {b : ByteArray} {f : File2} {n : String}
    (hc : Canonical b f) (seen : n ∈ enumNames f.base) : word n = true := by
  obtain ⟨a,mem,hit⟩ := List.mem_filterMap.mp seen
  cases h : a.value <;> simp only [h,Option.some.injEq] at hit
  case enum name tag =>
    subst name
    exact (canonical_enum_tokens hc (List.any_eq_true.mpr ⟨a,mem,beq_iff_eq.mpr h⟩)).1
  all_goals contradiction

private theorem canonical_role_lex {b : ByteArray} {f : File2} {r : Role}
    (hc : Canonical b f) (mem : r ∈ roles f.base) : LexRole r := by
  obtain ⟨a,mem,tag⟩ := List.mem_filterMap.mp mem
  obtain ⟨x,in',src⟩ := member_projection mem
  obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp in'
  have hit : a.value = .role r := by cases h : a.value <;> simp_all
  have own : x.value.base = .role r := src.trans hit
  have isRole := scope_row_check hc at'
  simp only [own,scopedStmt,scopeRole,Bool.and_eq_true] at isRole
  obtain ⟨_,⟨⟨⟨⟨hn,hb⟩,hr⟩,hm⟩,ho⟩⟩ := isRole
  refine ⟨hn,hb,hr,hm,?_⟩
  intro n read
  rw [read,beq_iff_eq] at ho
  subst n
  decide

private theorem lex_general_where {b : ByteArray} {f : File2} {d : Impl} {w : Where}
    (hc : Canonical b f) (hd : LexHead d.head) (ok : scopedWhere f.base d w = true) :
    LexWhere w := by
  simp only [scopedWhere,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨role,mem,gets⟩ := List.any_eq_true.mp ok.2
  have hrole := (canonical_role_lex hc mem).1
  simp only [Bool.and_eq_true,beq_iff_eq] at gets
  have input : word w.inputBinder = true := by
    cases h : d.head with
    | named n => simp [h] at ok
    | list x =>
      simp only [h,Bool.and_eq_true,beq_iff_eq] at ok
      rw [ok.1.1.1]
      simpa [h,LexHead] using hd
  have out : word w.outName = true := by rw [ok.1.2]; decide
  refine ⟨input,gets.1 ▸ hrole,out,?_⟩
  cases h : d.head with
  | named n => simp [h] at ok
  | list x =>
    cases r : w.expected with
    | named n =>
      simp only [h,r,validClosed,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at ok
      exact canonical_enum_word hc ok.1.1.2
    | outVar v =>
      simp only [h,r,Bool.and_eq_true,beq_iff_eq] at ok
      exact ok.1.1.2.1

private theorem lex_impl_from_grammar {b : ByteArray} {f : File2} {a : Row} {d : Impl}
    (hc : Canonical b f) (actual : a.base = .impl d) (ok : syntaxImpl f a d = true) :
    LexImpl d ∧ (∀ w, a.second = some w → LexWhere w) ∧
    (a.second = none ∨ d.whereClause.isSome = true) := by
  unfold syntaxImpl at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨recv,arg⟩,sep⟩,body⟩,hasRole⟩,head⟩,ordering⟩,clauses⟩,out⟩ := ok
  obtain ⟨r,mem,rm⟩ := List.any_eq_true.mp hasRole
  simp only [Bool.and_eq_true,beq_iff_eq] at rm
  have ro := canonical_role_lex hc mem
  have hd : LexHead d.head := by
    cases tag : d.head with
    | named n => exact canonical_enum_word hc (by simpa [tag,List.contains_iff_mem] using head)
    | list x => simpa [tag,LexHead] using head
  have all : ∀ w ∈ a.clauses, LexWhere w := fun w at' =>
    lex_general_where hc hd (List.all_eq_true.mp clauses w at')
  refine ⟨⟨rm.1.1 ▸ ro.1,hd,?_,?_,recv,rm.1.2 ▸ ro.2.2.2.1,arg,body⟩,?_,?_⟩
  · intro w h
    exact all w (by simp [Row.clauses,actual,h])
  · intro o ho
    have rOut : r.out = some o.name := by simpa [ho] using rm.2
    refine ⟨ro.2.2.2.2 _ rOut,?_⟩
    simp only [ho,Bool.and_eq_true,beq_iff_eq] at out
    cases val : o.rhs with
    | named n =>
      exact canonical_enum_word hc (by simpa [val,List.contains_iff_mem] using out.2)
    | outVar v =>
      have aVar : a.clauses.any (fun w => w.expected == .outVar v) = true := by simpa [val] using out.2
      obtain ⟨w,at',eq⟩ := List.any_eq_true.mp aVar
      have need := (all w at').2.2.2
      simpa [beq_iff_eq.mp eq,S1.rhsWord] using need
  · intro w h
    exact all w (by simp [Row.clauses,actual,h])
  · simpa using ordering

theorem canonical_row_lexical_and_ordered {b : ByteArray} {f : File2} {a : Located Row} {i : Nat}
    (hc : Canonical b f) (at' : f.rows[i]? = some a) : LexRow2 a.value ∧ (∀ d, a.value.base = .impl d → a.value.second = none ∨ d.whereClause.isSome = true) := by
  have ok := scope_row_check hc at'
  constructor
  · unfold LexRow2
    cases tag : a.value.base with
    | enum n t => simpa [tag,scopedStmt,Bool.and_eq_true,and_assoc,and_comm,and_left_comm] using ok
    | role r =>
      have base : f.base.rows[i]? = some ⟨a.span,a.value.base⟩ := by simp [File2.base,at']
      have mem : r ∈ roles f.base := List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? base,by simp [tag]⟩
      simp only [tag,Bool.and_eq_true] at ok
      exact ⟨canonical_role_lex hc mem,by simpa using ok.1⟩
    | impl d =>
      have v := lex_impl_from_grammar hc tag (by simpa [tag] using ok)
      exact ⟨v.1,v.2.1⟩
    | recursive rc =>
      simp only [tag,scopedStmt,Bool.and_eq_true,beq_iff_eq] at ok
      exact ⟨⟨ok.2.1.1.1.1.1,ok.2.1.1.1.1.2,ok.2.1.1.1.2,
        ok.2.1.2.symm ▸ ok.2.1.1.1.1.1,ok.2.2.symm ▸ ok.2.1.1.1.1.2⟩,by simpa using ok.1⟩
    | call c =>
      simp only [tag,scopedStmt,Bool.and_eq_true] at ok
      refine ⟨⟨ok.2.1.1.1,?_,ok.2.1.1.2⟩,by simpa using ok.1⟩
      cases operand : c.operand with
      | variant n t => exact canonical_enum_tokens hc (by simpa [operand] using ok.2.2)
      | recCall n k =>
        have timely : earlierRec f.base i n = true := by simpa [operand] using ok.2.2
        obtain ⟨sr,mem,same⟩ := List.any_eq_true.mp timely
        obtain ⟨orig,in',eq⟩ := member_projection (List.mem_of_mem_take mem)
        obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp in'
        cases h : sr.value <;> simp [h] at same
        rename_i rc
        have there := scope_row_check hc here
        simp only [eq.trans h,scopedStmt,Bool.and_eq_true,beq_iff_eq] at there
        exact same ▸ there.2.1.1.1.1.1
  · intro d tag
    exact (lex_impl_from_grammar hc tag (by simpa [tag] using ok)).2.2

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
