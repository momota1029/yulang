import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Frames648

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

/-- Count overlapping pairs of LF bytes/characters, with one bit for
the previous character. LF has one byte, so the delimiter positions
tracked by the lexical character scanner are the same delimiters. -/
def adjacentLF649 (prev : Bool) : List Char → Nat
  | [] => 0
  | a :: as =>
    (if prev && (a == '\n') then 1 else 0) + adjacentLF649 (a == '\n') as

def lastLF649 (prev : Bool) : List Char → Bool
  | [] => prev
  | a :: as => lastLF649 (a == '\n') as

theorem adjacent_append649 (prev : Bool) (as bs : List Char) :
    adjacentLF649 prev (as ++ bs) =
      adjacentLF649 prev as + adjacentLF649 (lastLF649 prev as) bs := by
  induction as generalizing prev with
  | nil => simp [adjacentLF649,lastLF649]
  | cons a as ih => simp [adjacentLF649,lastLF649,ih,Nat.add_assoc]

private theorem last_append649 (prev : Bool) (as bs : List Char) :
    lastLF649 prev (as ++ bs) = lastLF649 (lastLF649 prev as) bs := by
  induction as generalizing prev with
  | nil => rfl
  | cons a as ih => exact ih _

/-- Terminal LF appended to a block also detects a trailing embedded
LF, while the supplied previous bit detects a leading embedded LF. -/
def blockPenalty649 (xs : List Char) : Nat := adjacentLF649 true (xs ++ ['\n'])

theorem penalty_clean649 {xs : List Char} (h : blockPenalty649 xs = 0) :
    CleanBlock622 xs := by
  have core : ∀ (as : List Char) (prev : Bool), adjacentLF649 prev (as ++ ['\n']) = 0 → CleanBlock622 as := by
    intro as
    induction as with
    | nil => intro _ _; trivial
    | cons a as ih =>
      intro prev h
      cases as with
      | nil =>
        simp [adjacentLF649] at h
        intro na
        subst a
        simp at h
      | cons b bs =>
        have tail : adjacentLF649 (a == '\n') ((b::bs) ++ ['\n']) = 0 :=
          Nat.eq_zero_of_add_eq_zero_left h
        refine ⟨?_,ih _ tail⟩
        by_cases ha : a = '\n'
        · right
          intro hb
          subst a b
          simp [adjacentLF649] at tail
        · exact Or.inl ha
  exact core xs true h

theorem penalty_zero_of_clean_lines649 (ss : List String) (hn : ss ≠ [])
    (h : CleanLines623 ss) :
    blockPenalty649 (String.intercalate "\n" ss).toList = 0 := by
  have clear : ∀ (xs : List Char) (prev : Bool), xs ≠ [] → '\n' ∉ xs →
      adjacentLF649 prev xs = 0 ∧ lastLF649 prev xs = false := by
    intro xs
    induction xs with
    | nil => intro prev hn; contradiction
    | cons a as ih =>
      intro prev _ no
      have na : a ≠ '\n' := by
        intro eq
        exact no (by simp [eq])
      cases as with
      | nil => simp [adjacentLF649,lastLF649,na]
      | cons b bs =>
        have tail : '\n' ∉ b::bs := fun k => no (List.mem_cons_of_mem _ k)
        have hf := ih false (by simp) tail
        simpa [adjacentLF649,lastLF649,na] using hf
  induction ss with
  | nil => contradiction
  | cons a as ih =>
    have qa := h a (by simp)
    obtain ⟨cnt,lst⟩ := clear a.toList true qa.1 qa.2
    cases as with
    | nil =>
      simp [blockPenalty649,adjacent_append649,cnt,lst,adjacentLF649]
    | cons b bs =>
      have hb := ih (by simp) (fun s hs => h s (List.mem_cons_of_mem _ hs))
      have hnlf : "\n".toList = ['\n'] := rfl
      simpa only [blockPenalty649,String.intercalate_cons_cons,String.toList_append,
        List.append_assoc,adjacent_append649 true a.toList,cnt,lst,Nat.zero_add,
        hnlf,List.cons_append,List.nil_append,adjacentLF649,Bool.false_and,ite_false,
        beq_self_eq_true,Bool.false_eq_true,ite_false,Nat.zero_add] using hb

/-- Each separator contributes one unavoidable pair, and every extra
adjacent pair is recorded by the source block's penalty. This works even
when the competing partition has empty or malformed blocks. -/
theorem separator_score649 (blocks : List (List Char)) (nonempty : blocks ≠ []) :
    adjacentLF649 true (List.intercalate ['\n','\n'] blocks ++ ['\n']) =
      (blocks.length-1) + (blocks.map blockPenalty649).sum := by
  induction blocks with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => simp [blockPenalty649]
    | cons b bs =>
      have restEq := ih (by simp)
      have aux : adjacentLF649 true (a ++ ['\n','\n'] ++
          (List.intercalate ['\n','\n'] (b::bs) ++ ['\n'])) =
          blockPenalty649 a + 1 + adjacentLF649 true (List.intercalate ['\n','\n'] (b::bs) ++ ['\n']) := by
        rw [List.append_assoc]
        rw [adjacent_append649 true a]
        unfold blockPenalty649
        rw [adjacent_append649 true a ['\n']]
        cases lastLF649 true a <;> simp [adjacentLF649,List.cons_append,Nat.add_assoc] <;> omega
      rw [List.intercalate_cons_cons]
      simp only [List.append_assoc] at aux ⊢
      rw [aux,restEq]
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega

private theorem sumZero649 (xs : List Nat) : xs.sum = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih,Nat.add_eq_zero_iff] 

/-- Equal words and equal cardinality identify normalized blocks, with
cleanliness required only of the independent lexical (right) partition.
No cleanliness assumption is imposed on the projected blocks. -/
theorem partition_by_separator_budget649 (l r : List String) (nl : l ≠ []) (nr : r ≠ [])
    (len : l.length = r.length)
    (clean : ∀ s ∈ r, blockPenalty649 s.toList = 0)
    (same : (String.intercalate "\n\n" l ++ "\n").toUTF8 =
      (String.intercalate "\n\n" r ++ "\n").toUTF8) :
    l = r := by
  have e : String.intercalate "\n\n" l ++ "\n" =
      String.intercalate "\n\n" r ++ "\n" := by
    simpa only [String.toUTF8_eq_toByteArray,String.toByteArray_inj] using same
  have q := congrArg (fun s : String => adjacentLF649 true s.toList) e
  simp only [String.toList_append,String.toList_intercalate] at q
  have nll : l.map String.toList ≠ [] := by simpa using nl
  have nrr : r.map String.toList ≠ [] := by simpa using nr
  change adjacentLF649 true (List.intercalate ['\n','\n'] (l.map String.toList) ++ ['\n']) =
    adjacentLF649 true (List.intercalate ['\n','\n'] (r.map String.toList) ++ ['\n']) at q
  rw [separator_score649 _ nll,separator_score649 _ nrr] at q
  simp only [List.length_map,List.map_map,Function.comp_def,len] at q
  have cleanSum : (r.map fun s => blockPenalty649 s.toList).sum = 0 := by
    rw [sumZero649 _]
    intro x mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    exact clean _ hs
  have lsum : (l.map fun s => blockPenalty649 s.toList).sum = 0 := by omega
  apply clean_partition_unique648 l r nl nr ?_ (fun s hs => penalty_clean649 (clean _ hs)) same
  intro s hs
  apply penalty_clean649
  exact ((sumZero649 _).mp lsum) _ (List.mem_map.mpr ⟨s,hs,rfl⟩)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
