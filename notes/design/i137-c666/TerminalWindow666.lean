import Std

namespace Dots.I137.C666.TerminalWindow

abbrev Bytes := List UInt8

def notLF (b : UInt8) : Bool := b != 10

/-- Accepted fixture shape of Owner662's terminal_window: there is a final
ASCII LF, precisely one preceding nonempty raw line at the end, and the
previous LF (if any) is not part of that chosen line. Any CR is raw data
here, not the document-judge's notion of a physical CRLF boundary. -/
def parts (raw : Bytes) : Option (Bytes × Bytes) :=
  match raw.reverse with
  | 10 :: rest =>
    let main := rest.takeWhile notLF
    if main.isEmpty then none
    else some ((rest.dropWhile notLF).reverse,main.reverse)
  | _ => none

def window (raw : Bytes) : Option (Nat × Nat) :=
  (parts raw).map (fun (a,b) => (a.length,a.length+b.length))

def Boundary (prelude : Bytes) : Prop := prelude = [] ∨ ∃ p, prelude = p ++ [10]

def Shape (raw prelude body : Bytes) : Prop :=
  raw = prelude++body++[10] ∧ Boundary prelude ∧ body ≠ [] ∧ 10 ∉ body

private theorem take_has_no_lf (xs : Bytes) : 10 ∉ xs.takeWhile notLF := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    by_cases h : a = 10
    · subst a
      have f : notLF 10 = false := rfl
      simp [f]
    · have e : notLF a = true := by simp [notLF,h]
      simp [e,Ne.symm h,ih]

private theorem drop_is_empty_or_lf (xs : Bytes) :
    xs.dropWhile notLF = [] ∨ ∃ t, xs.dropWhile notLF = 10::t := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    by_cases h : a = 10
    · subst a
      have f : notLF 10 = false := rfl
      simp [f]
    · have e : notLF a = true := by simp [notLF,h]
      simpa [e] using ih

private theorem split_at_first_lf (pre after : Bytes) (clean : 10 ∉ pre)
    (boundary : after = [] ∨ ∃ t, after = 10::t) :
    (pre++after).takeWhile notLF = pre ∧ (pre++after).dropWhile notLF = after := by
  induction pre with
  | nil =>
    rcases boundary with rfl|⟨t,rfl⟩ <;> simp [notLF]
  | cons b bs ih =>
    have no : b ≠ 10 := fun e => clean (e ▸ List.mem_cons_self)
    have cleanTail : 10 ∉ bs := fun m => clean (.tail _ m)
    have hh := ih cleanTail
    have e : notLF b = true := by simp [notLF,no]
    simp [e,hh.1,hh.2]

theorem split_written_fixture (raw prelude body : Bytes) :
    parts raw = some (prelude,body) ↔ Shape raw prelude body := by
  constructor
  · intro h
    unfold parts at h
    split at h
    · rename_i rest rev
      dsimp at h
      split at h
      · contradiction
      · rename_i nempty
        have pairs := Option.some.inj h
        have l := congrArg Prod.fst pairs
        have r := congrArg Prod.snd pairs
        dsimp at l r
        rw [← l,← r]
        have partition :
            rest.takeWhile notLF ++ rest.dropWhile notLF = rest :=
          List.takeWhile_append_dropWhile
        have re := congrArg List.reverse rev
        have sep := congrArg List.reverse partition
        simp only [List.reverse_cons,List.reverse_reverse,List.reverse_append] at re sep
        refine ⟨?_,?_,?_,?_⟩
        · rw [← sep] at re
          exact re
        · rcases drop_is_empty_or_lf rest with e|⟨p,e⟩
          · exact Or.inl (by simp [e])
          · exact Or.inr ⟨p.reverse,by simp [e]⟩
        · intro e
          apply nempty
          exact List.isEmpty_iff.mpr (List.reverse_eq_nil_iff.mp e)
        · simpa only [List.mem_reverse] using take_has_no_lf rest
    · contradiction
  · rintro ⟨rfl,boundary,nonempty,clean⟩
    have bnd : prelude.reverse = [] ∨ ∃ t, prelude.reverse = 10::t := by
      rcases boundary with rfl|⟨p,rfl⟩
      · simp
      · exact Or.inr ⟨p.reverse,by simp⟩
    have nolf : 10 ∉ body.reverse := by simpa using clean
    have args := split_at_first_lf body.reverse prelude.reverse nolf bnd
    have nemp : body.reverse.isEmpty = false := by
      apply Bool.eq_false_iff.mpr
      intro all
      exact nonempty (List.reverse_eq_nil_iff.mp (List.isEmpty_iff.mp all))
    simp [parts,List.reverse_append,args.1,args.2,nemp]

theorem window_has_exact_raw_line (raw : Bytes) (lo hi : Nat) :
    window raw = some (lo,hi) ↔
    ∃ prelude body, Shape raw prelude body ∧ lo = prelude.length ∧ hi = prelude.length+body.length := by
  constructor
  · intro h
    unfold window at h
    cases hparts : parts raw with
    | none => simp [hparts] at h
    | some pair =>
      obtain ⟨a,b⟩ := pair
      simp [hparts,eq_comm] at h
      exact ⟨a,b,(split_written_fixture _ _ _).mp hparts,h.1,h.2⟩
  · rintro ⟨p,b,shape,rfl,rfl⟩
    simp [window,(split_written_fixture _ _ _).mpr shape]

theorem unique_terminal_segments (raw p b p' b' : Bytes)
    (x : Shape raw p b) (y : Shape raw p' b') : p = p' ∧ b = b' := by
  have e := (split_written_fixture _ _ _).mpr x
  have f := (split_written_fixture _ _ _).mpr y
  exact Prod.mk.inj (Option.some.inj (e.symm.trans f))

/-- Changing only the final delimiter from LF to CRLF adds one byte to this
fixture oracle's window. This is a deliberate boundary of the byte oracle;
it is not the sink-free line-document span or a parser claim. -/
theorem crlf_retains_cr (p b : Bytes) (boundary : Boundary p)
    (nonempty : b ≠ []) (noLF : 10 ∉ b) :
    window (p++b++[10]) = some (p.length,p.length+b.length) ∧
    window (p++b++[13,10]) = some (p.length,p.length+b.length+1) := by
  constructor
  · exact (window_has_exact_raw_line _ _ _).mpr ⟨p,b,⟨rfl,boundary,nonempty,noLF⟩,rfl,rfl⟩
  · apply (window_has_exact_raw_line _ _ _).mpr
    refine ⟨p,b++[13],⟨?_,boundary,?_,?_⟩,rfl,?_⟩
    · simp [List.append_assoc]
    · simp
    · simpa using noLF
    · simp [Nat.add_assoc]

#print axioms split_written_fixture
#print axioms window_has_exact_raw_line
#print axioms unique_terminal_segments
#print axioms crlf_retains_cr

end Dots.I137.C666.TerminalWindow
