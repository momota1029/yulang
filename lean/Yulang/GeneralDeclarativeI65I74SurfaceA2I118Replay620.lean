import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Reuse620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Located Span)
open S1.File596

def WrittenRow2 (r : Row) (tail : Input) : Input :=
  r.spell.toList ++ '\n' :: tail

def ReadsWrittenRow2 (r : Row) : Prop :=
  ∀ tail, scanRow2 (WrittenRow2 r tail) = some (r,tail)

def renderRows (xs : List (Located Row)) : String := (File2.mk xs).render

theorem render_cons (a : Located Row) (as : List (Located Row)) :
    renderRows (a::as) = a.value.spell ++ (if as = [] then "\n" else "\n\n" ++ renderRows as) := by
  cases as with
  | nil => simp [renderRows, File2.render]
  | cons x xs =>
    simp [renderRows,File2.render,String.append_assoc]

theorem row_spelling_nonempty (r : Row) : 0 < r.spell.toList.length := by
  cases r with
  | mk base second =>
    cases base <;> simp [Row.spell,Stmt.spell,implLead,String.toList_append]

theorem render_has_at_least_one_character_each (xs : List (Located Row)) :
    xs.length + 1 ≤ (renderRows xs).toList.length := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    rw [render_cons]
    cases as with
    | nil =>
      have length := row_spelling_nonempty a.value
      simp only [List.length_nil,List.length_cons,ite_true,String.toList_append,List.length_append]
      change 2 ≤ a.value.spell.toList.length + 1
      omega
    | cons b bs =>
      have two : "\n\n".toList.length = 2 := rfl
      simp only [List.cons_ne_nil,ite_false,List.length_cons,String.toList_append,List.length_append,two] at *
      omega

theorem scan_rows_reads_written_rows {xs : List (Located Row)} {fuel start : Nat}
    (hn : xs ≠ []) (hsize : xs.length ≤ fuel) (hpos : layout start xs = true)
    (hlex : ∀ a ∈ xs, ReadsWrittenRow2 a.value) :
    scanRows2 fuel start (renderRows xs).toList = some (xs,[]) := by
  induction xs generalizing fuel start with
  | nil => contradiction
  | cons a as ih =>
    cases fuel with
    | zero => simp at hsize
    | succ fuel =>
      obtain ⟨span,rest⟩ := by simpa only [layout,Bool.and_eq_true,beq_iff_eq] using hpos
      have head := hlex a (by simp)
      have located : (⟨⟨start,start + a.value.spell.utf8ByteSize⟩,a.value⟩ : Located Row) = a := by
        cases a
        simp_all
      rw [render_cons]
      cases as with
      | nil =>
        have shape : (a.value.spell ++ (if ([] : List (Located Row)) = [] then "\n" else
            "\n\n" ++ renderRows [])).toList = WrittenRow2 a.value [] := by
          simp [WrittenRow2,String.toList_append]
        rw [shape,scanRows2,head []]
        simp only [Option.bind_eq_bind,Option.bind_some,located,Option.pure_def]
      | cons t ts =>
        have shape : (a.value.spell ++ (if t::ts = [] then "\n" else "\n\n" ++ renderRows (t::ts))).toList =
            WrittenRow2 a.value ('\n' :: (renderRows (t::ts)).toList) := by
          simp [WrittenRow2,String.toList_append]
        have fuelEnough : (t::ts).length ≤ fuel := by
          simp only [List.length_cons] at hsize ⊢
          omega
        have next := ih (fuel := fuel) (start := start + a.value.spell.utf8ByteSize + 2) (by simp)
          fuelEnough rest (fun z mz => hlex z (List.mem_cons_of_mem _ mz))
        have large := render_has_at_least_one_character_each (t::ts)
        rw [shape,scanRows2,head]
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases chars : (renderRows (t::ts)).toList with
        | nil => simp [chars] at large
        | cons ch cs =>
          simp only [chars] at next
          simp only [next,located,Option.bind_some,Option.pure_def]

theorem scan_document_reads_canonical_layout {f : File2}
    (h : layout 0 f.rows = true) (hlex : ∀ a ∈ f.rows, ReadsWrittenRow2 a.value) :
    scanDocument f.render = some (f.rows,[]) := by
  cases f with
  | mk rows =>
    cases rows with
    | nil => rfl
    | cons a as =>
      have large := render_has_at_least_one_character_each (a::as)
      have ne : (renderRows (a::as)).toList ≠ ['\n'] := by
        intro eq
        rw [eq] at large
        simp at large
      change (if (renderRows (a::as)).toList = ['\n'] then some ([],[]) else
        scanRows2 ((renderRows (a::as)).toList.length+1) 0 (renderRows (a::as)).toList) =
        some (a::as,[])
      rw [ite_eq_right ne]
      exact scan_rows_reads_written_rows (by simp) (by omega) h hlex

theorem decoder_reads_original_canonical_layout {b : ByteArray} {f : File2}
    (hc : Canonical b f) (hlex : ∀ a ∈ f.rows, ReadsWrittenRow2 a.value) :
    decode b = some f :=
  decode_of_scanned_canonical hc (scan_document_reads_canonical_layout hc.2.1 hlex)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
