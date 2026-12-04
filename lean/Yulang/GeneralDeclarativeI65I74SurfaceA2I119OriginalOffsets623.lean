import Yulang.GeneralDeclarativeI65I74SurfaceA2I119CanonicalDecode623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

def declSpellingPrefix623 (ps : File) : String :=
  String.join (ps.map (fun r => r.emit ++ "\n\n"))

theorem decl_prefix_size623 (ps : File) :
    (declSpellingPrefix623 ps).utf8ByteSize = (ps.map (fun r => r.emit.utf8ByteSize + 2)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [declSpellingPrefix623,List.map_cons,String.join_cons,String.utf8ByteSize_append,
      List.sum_cons,show "\n\n".utf8ByteSize = 2 from rfl]
    exact congrArg (p.emit.utf8ByteSize+2+·) ih

private theorem canonical_prefix_render623 (ps : File) (a b : Call) :
    String.intercalate "\n\n" (canonicalBlocks623 ps a b) =
      declSpellingPrefix623 ps ++ (a.emit ++ "\n" ++ b.emit) := by
  unfold canonicalBlocks623 declSpellingPrefix623
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hn : ps.map Row.emit ++ [String.intercalate "\n" [a.emit,b.emit]] ≠ [] := by simp
    have sp := String.intercalate_cons_of_ne_nil (s:="\n\n") (t:=p.emit) hn
    have hl : (p::ps).map Row.emit ++ [String.intercalate "\n" [a.emit,b.emit]] =
        p.emit :: (ps.map Row.emit ++ [String.intercalate "\n" [a.emit,b.emit]]) := rfl
    rw [hl,sp,ih]
    simp [String.append_assoc]

theorem source_text_with_two_calls623 (ps : File) (a b : Call) :
    sourceText (ps ++ [Row.call a,Row.call b]) =
      ((declSpellingPrefix623 ps ++ a.emit) ++ "\n" ++ b.emit) ++ "\n" := by
  rw [canonical_render_blocks623,canonical_prefix_render623]
  simp only [String.append_assoc]

theorem decl_prefix_append623 (xs ys : File) :
    declSpellingPrefix623 (xs ++ ys) = declSpellingPrefix623 xs ++ declSpellingPrefix623 ys := by
  induction xs with
  | nil => simp [declSpellingPrefix623]
  | cons x xs ih =>
    have eq : ∀ zs : File, declSpellingPrefix623 (x :: zs) =
        x.emit ++ "\n\n" ++ declSpellingPrefix623 zs := by intro zs; simp only [declSpellingPrefix623,List.map_cons,String.join_cons]
    rw [List.cons_append,eq,ih,eq]
    simp only [String.append_assoc]

theorem factor_written_impl_source623 {bytes : ByteArray} {f : File} {q : Nat}
    {i : Nat} {d : Imp} (hc : CanonicalSource bytes f q) (h : ImpAt f i d) :
    ∃ left right : String, sourceText f = (left ++ d.emit) ++ right ∧
      left.utf8ByteSize = rowOffset f i := by
  obtain ⟨ps,a,b,rfl,_,_,_,_⟩ := canonical_top_level_decomposition623 hc
  have fi : i < (ps ++ [Row.call a,Row.call b]).length := (List.getElem?_eq_some_iff.mp h).choose
  have pi : i < ps.length := by
    by_cases p : i < ps.length
    · exact p
    · unfold ImpAt at h
      rw [List.getElem?_append_right (by omega)] at h
      have bound : i < ps.length + 2 := by simpa using fi
      have disj : i - ps.length = 0 ∨ i - ps.length = 1 := by omega
      rcases disj with h0 | h1
      · simp [h0] at h
      · simp [h1] at h
  have hx : ps[i]? = some (.impl d) := by
    unfold ImpAt at h
    rwa [List.getElem?_append_left pi] at h
  have atP : ps[i]'pi = .impl d := by
    apply Option.some.inj
    rwa [← List.getElem?_eq_getElem pi]
  have form : ps = ps.take i ++ (.impl d :: ps.drop (i+1)) := by
    rw [← atP,← List.drop_eq_getElem_cons pi,List.take_append_drop]
  let left := declSpellingPrefix623 (ps.take i)
  let right := "\n\n" ++ declSpellingPrefix623 (ps.drop (i+1)) ++ a.emit ++ "\n" ++ b.emit ++ "\n"
  refine ⟨left,right,?_,?_⟩
  · rw [source_text_with_two_calls623]
    have splitPrefix : declSpellingPrefix623 ps = left ++ (d.emit ++ "\n\n") ++
        declSpellingPrefix623 (ps.drop (i+1)) := by
      conv => lhs; rw [form,decl_prefix_append623]
      unfold left
      simp [declSpellingPrefix623,Row.emit,String.append_assoc]
    rw [splitPrefix]
    simp only [right,String.append_assoc]
  · have take : (ps ++ [Row.call a,Row.call b]).take i = ps.take i :=
      List.take_append_of_le_length (Nat.le_of_lt pi)
    have notLast : i+1 ≠ (ps ++ [Row.call a,Row.call b]).length := by simp <;> omega
    simp only [left,decl_prefix_size623,rowOffset,take,notLast,ite_false,Nat.sub_zero]

theorem factor_canonical_consumer_source623 {bytes : ByteArray} {f : File} {q : Nat} {b : Call}
    (h : CanonicalSource bytes f q) (atCall : f[q]? = some (Row.call b)) :
    ∃ left : String, sourceText f = left ++ b.emit ++ "\n" ∧ left.utf8ByteSize = rowOffset f q := by
  obtain ⟨ps,a,b',rfl,_,_,_,_⟩ := canonical_top_level_decomposition623 h
  have eq : q = ps.length + 1 := by
    have e := h.2.2.1
    simp only [List.length_append,List.length_cons,List.length_nil] at e
    omega
  subst q
  have same : b' = b := by
    rw [List.getElem?_append_right (by omega)] at atCall
    have sub : ps.length + 1 - ps.length = 1 := by omega
    rw [sub] at atCall
    exact Row.call.inj (Option.some.inj atCall)
  subst b'
  refine ⟨declSpellingPrefix623 ps ++ a.emit ++ "\n",source_text_with_two_calls623 ps a b,?_⟩
  have ht : (ps ++ [Row.call a,Row.call b]).take (ps.length + 1) = ps ++ [Row.call a] := by
    rw [List.take_append,List.take_of_length_le (by omega)]
    simp
  have hl : ps.length + 1 + 1 = (ps ++ [Row.call a,Row.call b]).length := by simp <;> omega
  simp only [rowOffset,ht,hl,ite_true,List.map_append,List.map_cons,
    List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,
    show (Row.call a).emit = a.emit from rfl,
    String.utf8ByteSize_append,decl_prefix_size623,show "\n".utf8ByteSize = 1 from rfl]
  omega

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
