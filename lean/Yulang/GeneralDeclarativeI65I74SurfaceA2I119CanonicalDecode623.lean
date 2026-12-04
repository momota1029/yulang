import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ByteBlock623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Composition622
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Ingress622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

theorem canonical_top_level_decomposition623 {bytes : ByteArray} {f : File} {q : Nat}
    (h : CanonicalSource bytes f q) :
    ∃ ds : File, ∃ a b : Call,
      f = ds ++ [Row.call a,Row.call b] ∧
      ds.all sourceDecl = true ∧ ds.all Row.lexical = true ∧
      Row.lexical (Row.call a) = true ∧ Row.lexical (Row.call b) = true := by
  obtain ⟨_,hq,hlen,hlex,hpre,a,b,ha,hb⟩ := h
  let ds := f.take (q-1)
  have ap : q-1 < f.length := by omega
  have bp : q < f.length := by omega
  have ep : f[q-1]'ap = Row.call a := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem ap]
    exact ha
  have eq : f[q]'bp = Row.call b := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem bp]
    exact hb
  have step : q-1+1 = q := by omega
  have rest : f.drop (q-1) = [Row.call a,Row.call b] := by
    rw [List.drop_eq_getElem_cons ap,ep,step,List.drop_eq_getElem_cons bp,eq,
      List.drop_eq_nil_of_le (by omega)]
  have ff : f = ds ++ [Row.call a,Row.call b] := by
    rw [← rest]
    exact (List.take_append_drop (q-1) f).symm
  have hall : (ds.all Row.lexical && Row.lexical (Row.call a) && Row.lexical (Row.call b)) = true := by
    rw [ff,List.all_append] at hlex
    simpa [Bool.and_assoc] using hlex
  simp only [Bool.and_eq_true] at hall
  exact ⟨ds,a,b,ff,hpre,hall.1.1,hall.1.2,hall.2⟩

def canonicalBlocks623 (ps : File) (a b : Call) : List String :=
  ps.map Row.emit ++ [String.intercalate "\n" [a.emit,b.emit]]

theorem canonical_render_blocks623 (ps : File) (a b : Call) :
    sourceText (ps ++ [Row.call a,Row.call b]) =
      String.intercalate "\n\n" (canonicalBlocks623 ps a b) ++ "\n" := by
  unfold sourceText canonicalBlocks623
  have n : (ps ++ [Row.call a,Row.call b]).length - 2 = ps.length := by simp
  rw [n,List.take_append_length]
  have l : (((ps ++ [Row.call a,Row.call b]).reverse.take 2).reverse) = [Row.call a,Row.call b] := by
    rw [List.reverse_append]
    rfl
  rw [l]
  rfl

theorem canonical_blocks_clean623 {ps : File} {a b : Call}
    (hl : ps.all Row.lexical = true) (ha : Row.lexical (Row.call a) = true)
    (hb : Row.lexical (Row.call b) = true) :
    ∀ s ∈ canonicalBlocks623 ps a b, CleanBlock622 s.toList := by
  intro s hs
  rw [canonicalBlocks623,List.mem_append,List.mem_singleton] at hs
  rcases hs with h | rfl
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    rw [row_spell_via_lines623]
    exact cleanBlock_of_lines623 _ (declaration_lines_clean623 r (List.all_eq_true.mp hl r hr))
  · apply cleanBlock_of_lines623
    intro s hs
    simp at hs
    rcases hs with rfl|rfl
    · exact call_clean_line623 a ha
    · exact call_clean_line623 b hb

theorem canonical_blocks_parse623 (ps : File) (a b : Call)
    (hd : ps.all sourceDecl = true) (hl : ps.all Row.lexical = true)
    (ha : Row.lexical (Row.call a) = true) (hb : Row.lexical (Row.call b) = true) :
    (canonicalBlocks623 ps a b).mapM parseBlock =
      some (ps.map (fun r => [r]) ++ [[Row.call a,Row.call b]]) := by
  induction ps with
  | nil =>
    change [String.intercalate "\n" [a.emit,b.emit]].mapM parseBlock = some [[Row.call a,Row.call b]]
    exact mapM_block_cons622 (parse_final_calls_block623 a b ha hb) rfl
  | cons r rs ih =>
    have ⟨hr,ht⟩ : sourceDecl r = true ∧ rs.all sourceDecl = true := by simpa using hd
    have ⟨lr,lt⟩ : r.lexical = true ∧ rs.all Row.lexical = true := by simpa using hl
    exact mapM_block_cons622 (parse_declaration_block623 r hr lr) (ih ht lt)

private theorem flatten_single_blocks623 (ds tail : File) :
    (ds.map (fun r => [r]) ++ [tail]).flatten = ds ++ tail := by
  induction ds <;> simp_all

/-- The frozen byte-ingress obligation holds even for a source rejected
later during release. No claim, roster, or typing is assumed. -/
theorem canonical_original_byte_ingress_holds623 : CanonicalByteIngress622 := by
  intro bytes f q h
  obtain ⟨ps,a,b,rfl,hd,hl,ha,hb⟩ := canonical_top_level_decomposition623 h
  have render := canonical_render_blocks623 ps a b
  have frame := trailing_lf_frames622 (String.intercalate "\n\n" (canonicalBlocks623 ps a b))
  have utf : String.fromUTF8? bytes = some (sourceText (ps ++ [Row.call a,Row.call b])) := by
    rw [h.1]
    exact S1.string_from_its_own_bytes _
  have un : unframe (sourceText (ps ++ [Row.call a,Row.call b])) "" "\n" =
      some (String.intercalate "\n\n" (canonicalBlocks623 ps a b)) :=
    render.symm ▸ frame
  have split := split_all_good_blocks622 (canonicalBlocks623 ps a b) (by simp [canonicalBlocks623])
    (canonical_blocks_clean623 hl ha hb)
  exact compose_source_decoder622 utf un split (canonical_blocks_parse623 ps a b hd hl ha hb)
    (flatten_single_blocks623 ..) rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
