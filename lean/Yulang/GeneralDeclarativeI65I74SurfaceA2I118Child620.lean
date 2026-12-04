import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Names620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Span Located)

def WritesGroundChild (f : File2) (i : Nat) (label : String) (body : Span) (v : String) (e : Nat) : Prop :=
  ∃ (a : Located Row) (d : Impl) (o : Output),
    WrittenImplAt f i a d ∧ d.whereClause = none ∧ a.value.second = none ∧
    d.output = some o ∧ o.name = label ∧ o.rhs = .named v ∧
    EnumNamedAt f v e ∧ body = OriginBodies a d ""

private theorem empty_impl_clauses {a : Located Row} {d : Impl} (h : a.value.base = .impl d) :
    a.value.clauses.isEmpty = true ↔ d.whereClause = none ∧ a.value.second = none := by
  cases l : d.whereClause <;> cases r : a.value.second <;> simp [Row.clauses,h,l,r]

theorem read_child_writes_only_independent_ground_value {f : File2}
    {i : Nat} {label : String} {body : Span} {v : String} {e : Nat}
    (h : readChildren f i label = some (body,v,e)) : WritesGroundChild f i label body v e := by
  cases row : readImpl f i with
  | none => simp [readChildren,row] at h
  | some p =>
    obtain ⟨a,d⟩ := p
    have written := read_impl_iff_written_impl.mp row
    by_cases empty : a.value.clauses.isEmpty = true
    · obtain ⟨first,second⟩ := (empty_impl_clauses written.2).mp empty
      cases out : d.output with
      | none => simp [readChildren,row,out] at h
      | some o =>
        by_cases eq : o.name = label
        · cases rhs : o.rhs with
          | outVar _ => simp [readChildren,row,out,eq,rhs] at h
          | named n =>
            cases looked : namedAt f n with
            | none => simp [readChildren,row,out,eq,rhs,looked] at h
            | some k =>
              simp [readChildren,row,out,eq,rhs,looked,Prod.mk.injEq] at h
              rcases h with ⟨_,hBody,rfl,rfl⟩
              subst body
              exact ⟨a,d,o,written,first,second,out,eq,rhs,namedAt_reads_an_authored_enum looked,
                by simp [Row.body,second,implWherePrefix,first,OriginBodies]⟩
        · simp [readChildren,row,out,eq] at h
    · simp [readChildren,row] at h
      exact (empty (by simp [h.1])).elim

theorem each_independent_ground_child_write_is_read_back {b : ByteArray} {f : File2}
    {i : Nat} {label : String} {body : Span} {v : String} {e : Nat}
    (canon : Canonical b f) (h : WritesGroundChild f i label body v e) :
    readChildren f i label = some (body,v,e) := by
  obtain ⟨a,d,o,real,first,second,out,name,rhs,enumSite,rfl⟩ := h
  have read := read_impl_iff_written_impl.mpr real
  simp [readChildren,read,out,name,rhs,canonical_enum_lookup_is_complete canon enumSite,
    Row.body,Row.clauses,real.2,second,implWherePrefix,first,OriginBodies]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
