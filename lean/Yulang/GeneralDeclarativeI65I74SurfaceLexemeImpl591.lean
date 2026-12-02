import Yulang.GeneralDeclarativeI65I74SurfaceLexemeSlices591

/-! Joint evidence about a written impl and its actual literal children. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

def ImplPrefix (d : Impl) : String :=
  "impl " ++ d.roleName ++ " " ++ spelling d.head ++ ":\n    "

def ImplMiddle (d : Impl) : String :=
  match d.prereq with
  | none => ""
  | some c => clauseText c.value ++ "\n    "

def ImplMethod (d : Impl) : String :=
  "our " ++ d.receiverBinder ++ "." ++ d.method ++ " " ++ d.argumentBinder ++ " = "

def ImplText (d : Impl) : String :=
  ImplPrefix d ++ ImplMiddle d ++ ImplMethod d ++ quoted d.rhs.value

def WhereBytes (f : File) (s : Span) (d : Impl) : Prop :=
  ∀ cl, d.prereq = some cl →
    BytesAt f cl.span (clauseText cl.value) ∧ Span.inside s cl.span = true ∧
      cl.span.endByte ≤ d.rhs.span.startByte

def ImplBytes (f : File) (s : Span) (d : Impl) : Prop :=
  BytesAt f s (ImplText d) ∧ BytesAt f d.rhs.span (quoted d.rhs.value) ∧
    Span.inside s d.rhs.span = true ∧ WhereBytes f s d

theorem inside_end_le {outer inner : Span} (h : Span.inside outer inner = true) :
    inner.endByte ≤ outer.endByte := by
  simpa only [Span.inside, decide_eq_true_eq] using (show
    outer.startByte ≤ inner.startByte ∧ inner.startByte < inner.endByte ∧
      inner.endByte ≤ outer.endByte from by simpa only [Span.inside, decide_eq_true_eq] using h).2.2

theorem original_impl_has_exact_source_tokens {f : File} {i : Nat}
    {row : Located Statement} {d : Impl}
    (sc : SyntaxScope f) (atRow : f.statements[i]? = some row)
    (tag : row.value = .implementation d) : ImplBytes f row.span d := by
  obtain ⟨sp,_,inside⟩ := spelling_of_original_row sc atRow
  unfold SourceSpelling at sp
  rw [tag] at sp inside
  simp only [Bool.and_eq_true_iff] at sp
  have text := sp.1.2
  have offset : atOffset row.span d.rhs.span (ImplPrefix d ++ ImplMiddle d ++ ImplMethod d)
      (quoted d.rhs.value) = true := sp.2
  have all : BytesAt f row.span (ImplText d) :=
    (bytes_at_iff_text_at ..).mpr text
  have bp := Bool.and_eq_true_iff.mp inside
  have lit : BytesAt f d.rhs.span (quoted d.rhs.value) :=
    child_bytes_of_spelling (post := "") (by simpa only [String.append_empty,ImplText] using all)
      offset (inside_end_le bp.1)
  refine ⟨all,lit,bp.1,?_⟩
  intro cl hc
  have clInside : Span.inside row.span cl.span = true ∧
      cl.span.endByte ≤ d.rhs.span.startByte := by
    simpa only [hc,Bool.and_eq_true_iff,decide_eq_true_eq] using bp.2
  have clOffset : atOffset row.span cl.span (ImplPrefix d) (clauseText cl.value) = true := by
    have e := sp.1.1.1.2
    simp only [hc,Bool.and_eq_true_iff] at e
    exact e.2
  have allWhere : BytesAt f row.span
      ((ImplPrefix d ++ clauseText cl.value) ++
        ("\n    " ++ ImplMethod d ++ quoted d.rhs.value)) := by
    simpa only [ImplText,ImplMiddle,hc,String.append_assoc] using all
  exact ⟨child_bytes_of_spelling allWhere clOffset (inside_end_le clInside.1),clInside⟩

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
