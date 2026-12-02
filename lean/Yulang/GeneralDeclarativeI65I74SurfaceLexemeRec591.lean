import Yulang.GeneralDeclarativeI65I74SurfaceLexemeCall591

/-! The annotation and recursive record have separate written origins.
In particular a generated raw equation is not an equality written by the author. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

def RecHead (r : RecBinder) : String := "my " ++ r.name ++ "(" ++ r.param ++ ": "
def RecTail : String := ") = "
def RecText (r : RecBinder) : String :=
  "{" ++ r.field ++ ": " ++ r.callee ++ " " ++ r.argument ++ "}"

def RecAnnotation (outer : Span) (r : RecBinder) : Span :=
  ⟨outer.startByte + (RecHead r).utf8ByteSize,
    outer.startByte + (RecHead r).utf8ByteSize + "int".utf8ByteSize⟩

def RecBytes (f : File) (s : Span) (r : RecBinder) : Prop :=
  BytesAt f s (RecHead r ++ "int" ++ RecTail ++ RecText r) ∧
  BytesAt f (RecAnnotation s r) "int" ∧
  BytesAt f r.rhs (RecText r) ∧
  Span.inside s r.rhs = true ∧ (RecAnnotation s r).endByte ≤ r.rhs.startByte

theorem original_recursive_record_has_exact_source_tokens {f : File} {i : Nat}
    {row : Located Statement} {r : RecBinder} (sc : SyntaxScope f)
    (loc : f.statements[i]? = some row) (tag : row.value = .recursive r) :
    RecBytes f row.span r := by
  obtain ⟨spell,_,nested⟩ := spelling_of_original_row sc loc
  unfold SourceSpelling at spell
  rw [tag] at spell nested
  simp only [Bool.and_eq_true_iff] at spell
  have prologue : RecHead r ++ "int" ++ RecTail =
      "my " ++ r.name ++ "(" ++ r.param ++ ": int) = " := by
    simp only [RecHead,RecTail,String.append_assoc]
    rfl
  have full : BytesAt f row.span (RecHead r ++ "int" ++ RecTail ++ RecText r) := by
    apply (bytes_at_iff_text_at ..).mpr
    simpa only [prologue,RecText] using spell.1.2
  have atRhs : atOffset row.span r.rhs (RecHead r ++ "int" ++ RecTail) (RecText r) = true :=
    by simpa only [prologue,RecText] using spell.2
  have rhs : BytesAt f r.rhs (RecText r) :=
    child_bytes_of_spelling (post := "") (by rwa [String.append_empty]) atRhs (inside_end_le nested)
  have before : (RecAnnotation row.span r).endByte ≤ r.rhs.startByte := by
    simp only [atOffset,Bool.and_eq_true_iff,beq_iff_eq,String.utf8ByteSize_append] at atRhs
    simp only [RecAnnotation]
    omega
  have annotation : BytesAt f (RecAnnotation row.span r) "int" := by
    apply child_bytes_of_spelling (post := RecTail ++ RecText r)
    · simpa only [String.append_assoc] using full
    · simp [atOffset,RecAnnotation]
    · exact Nat.le_trans before (Nat.le_trans (Nat.le_of_lt (of_decide_eq_true nested).2.1)
        (inside_end_le nested))
  exact ⟨full,annotation,rhs,nested,before⟩

theorem token_at_one_original_span_is_unique {f : File} {s : Span} {a b : String}
    (ha : BytesAt f s a) (hb : BytesAt f s b) : a = b := by
  exact String.toByteArray_inj.mp (ha.symm.trans hb)

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
