import Yulang.I137C661Source

namespace I137Terminal661

private theorem badChar {f : Char → Bool} {xs : List Char} {c : Char}
    (ok : xs.all f = true) (bad : f c = false) : c ∉ xs := by
  intro h
  have yes := List.all_eq_true.mp ok c h
  rw [bad] at yes
  contradiction

private theorem cannotHead {f : Char → Bool} {c : Char}
    (ok : f c = true) (lf : f '\n' = false) : '\n' ≠ c := by
  intro he
  subst c
  rw [lf] at ok
  contradiction

theorem single_physical_line {xs : List Char} {ts : List Token}
    (h : Lexed xs ts) : '\n' ∉ xs := by
  induction h with
  | empty => simp
  | word w mx _ ih =>
    have hd := cannotHead w (by decide)
    have tail := badChar mx.1 (by decide : nameTail '\n' = false)
    simp [hd,tail,ih]
  | gap w mx _ ih =>
    have hd := cannotHead w (by decide)
    have tail := badChar mx.1 (by decide : horizontal '\n' = false)
    simp [hd,tail,ih]
  | path _ ih => simp [ih]
  | arrow _ ih => simp [ih]
  | literal ok _ ih =>
    have tail := badChar ok (by decide : simpleLiteralChar '\n' = false)
    simp [tail,ih]
  | @mark c rest toks punct _ _ ih =>
    have hd : '\n' ≠ c := by
      intro eq
      rw [← eq] at punct
      simp [Punct] at punct
    simp [hd,ih]

theorem written_line_no_LF {s : String} (h : ByteLineWritten s) : '\n' ∉ s.toList := by
  obtain ⟨ts,lex,_⟩ := h
  exact single_physical_line lex

end I137Terminal661

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Terminal661

/-- Recover a terminal line from the last physical LF before it, without
trusting an externally picked pair of coordinates. -/
def tailAfterLF (xs : List Char) : List Char :=
  (xs.reverse.takeWhile (· != '\n')).reverse

theorem tail_after_LF (l r : List Char) (h : l.getLast? = some '\n') (one : '\n' ∉ r) :
    tailAfterLF (l ++ r) = r := by
  have all : ∀ a ∈ r.reverse, (a != '\n') = true := by
    intro c hc
    apply bne_iff_ne.mpr
    intro eq
    subst c
    exact one (List.mem_reverse.mp hc)
  have stop : l.reverse.takeWhile (· != '\n') = [] := by
    have front := List.head?_reverse.trans h
    obtain ⟨before,rev⟩ := List.head?_eq_some_iff.mp front
    rw [rev]
    simp
  unfold tailAfterLF
  simp only [List.reverse_append,List.takeWhile_append_of_pos all,stop,List.append_nil,
    List.reverse_reverse]

private theorem decodeRound (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  change String.fromUTF8? s.toByteArray = _
  unfold String.fromUTF8?
  rw [dite_eq_left s.isValidUTF8]
  cases s
  rfl

private theorem toUTF8_injective {a b : String} (h : a.toUTF8 = b.toUTF8) : a = b := by
  have da : String.fromUTF8? a.toUTF8 = some a := decodeRound a
  have db : String.fromUTF8? b.toUTF8 = some b := decodeRound b
  rw [h,db] at da
  exact (Option.some.inj da).symm

theorem slices_reconstruct {files : List OriginalFile} {site : FileSite} {pre line : String}
    (h : SlicesWritten files site pre line) :
    ∃ f, files.filter (fun f => f.path == site.path) = [f] ∧
      f.bytes = (pre ++ line ++ "\n").toUTF8 := by
  obtain ⟨f,one,⟨lt,sz,last⟩,left,right⟩ := h
  have le : site.hi ≤ f.bytes.size := by omega
  refine ⟨f,one,?_⟩
  have join1 := ByteArray.extract_eq_extract_append_extract (a := f.bytes) (i := 0)
      (k := site.hi) site.lo (Nat.zero_le _) (Nat.le_of_lt lt)
  have join2 := ByteArray.extract_eq_extract_append_extract (a := f.bytes) (i := 0)
      (k := f.bytes.size) site.hi (Nat.zero_le _) le
  rw [join1,← left.2,← right.2,last,ByteArray.extract_zero_size] at join2
  simpa only [String.toUTF8_eq_toByteArray,String.toByteArray_append] using join2

/-- If the bytes of the original file decompose as a line after an LF,
any accepted candidate at that same path must use that exact prefix and
terminal line, even if given a different guessed window from the packer. -/
theorem terminal_pair_unique (files : List OriginalFile) (s t : FileSite)
    (path : s.path = t.path) (a b c d : String)
    (ab : SlicesWritten files s a b) (cd : SlicesWritten files t c d)
    (aLF : a.toList.getLast? = some '\n') (cLF : c.toList.getLast? = some '\n')
    (oneB : '\n' ∉ b.toList) (oneD : '\n' ∉ d.toList) : a = c ∧ b = d := by
  obtain ⟨f,p,allF⟩ := slices_reconstruct ab
  obtain ⟨g,q,allG⟩ := slices_reconstruct cd
  rw [← path] at q
  have sameFile : f = g := (List.cons.inj (p.symm.trans q)).1
  subst g
  have whole := toUTF8_injective (allF.symm.trans allG)
  have body := congrArg String.toList whole
  simp only [String.toList_append, List.append_left_inj] at body
  have sameTail := congrArg tailAfterLF body
  rw [tail_after_LF a.toList b.toList aLF oneB,tail_after_LF c.toList d.toList cLF oneD] at sameTail
  have eq : b = d := String.toList_inj.mp sameTail
  subst d
  exact ⟨String.toList_inj.mp (by simpa using body),rfl⟩

#print axioms I137Terminal661.single_physical_line
#print axioms tail_after_LF
#print axioms slices_reconstruct
#print axioms terminal_pair_unique

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
