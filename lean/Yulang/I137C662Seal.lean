import Yulang.I137C661Source

namespace I137Header662

open I137Terminal661

/-- Deliberately small: the first physical line begins with a literal root
`mod` declaration. In particular a comment-shaped string or later root line
cannot be substituted for this prefix. This is not a port of Rust's header. -/
def WrittenSeal (cs : List Char) : Prop :=
  ∃ c nm rest, nameHead c = true ∧ nm.all nameTail = true ∧
    cs = ['m','o','d',' ',c] ++ nm ++ [';','\n'] ++ rest

def suffixSeal : List Char → Bool
  | ';'::'\n'::_ => true
  | c::rest => nameTail c && suffixSeal rest
  | [] => false

def readSeal : List Char → Bool
  | 'm'::'o'::'d'::' '::c::rest => nameHead c && suffixSeal rest
  | _ => false

private theorem suffix_sound {cs : List Char} (h : suffixSeal cs = true) :
    ∃ nm rest, nm.all nameTail = true ∧ cs = nm ++ [';','\n'] ++ rest := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    by_cases csc : c = ';'
    · subst c
      cases cs with
      | nil => contradiction
      | cons d cs =>
        by_cases dlf : d = '\n'
        · subst d
          exact ⟨[],cs,rfl,rfl⟩
        · simp [suffixSeal,dlf,nameTail] at h
    · have h' : nameTail c = true ∧ suffixSeal cs = true := by
        cases cs with
        | nil => simp [suffixSeal] at h
        | cons d cs => simp [suffixSeal,csc,Bool.and_eq_true] at h ⊢; exact h
      obtain ⟨nm,rest,all,eq⟩ := ih h'.2
      exact ⟨c::nm,rest,by simp [h'.1,all],by simp [eq]⟩

private theorem suffix_complete (nm rest : List Char) (h : nm.all nameTail = true) :
    suffixSeal (nm ++ [';','\n'] ++ rest) = true := by
  induction nm with
  | nil => rfl
  | cons c nm ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ne : c ≠ ';' := by
      intro q; subst c
      exact (by decide : nameTail ';' ≠ true) h.1
    have step : ∀ ys, suffixSeal (c::ys) = (nameTail c && suffixSeal ys) := by
      intro ys
      cases ys with
      | nil => simp [suffixSeal]
      | cons y ys => simp [suffixSeal,ne]
    change suffixSeal (c :: (nm ++ [';','\n'] ++ rest)) = true
    rw [step,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

theorem read_seal_iff (cs : List Char) : readSeal cs = true ↔ WrittenSeal cs := by
  constructor
  · intro h
    unfold readSeal at h
    split at h
    next c rest =>
      rw [Bool.and_eq_true] at h
      obtain ⟨n,h⟩ := h
      obtain ⟨nm,xs,tail,eq⟩ := suffix_sound h
      exact ⟨c,nm,xs,n,tail,by simp [eq]⟩
    next => contradiction
  · rintro ⟨c,nm,rest,n,tail,rfl⟩
    change (nameHead c && suffixSeal (nm ++ [';','\n'] ++ rest)) = true
    rw [Bool.and_eq_true]
    exact ⟨n,suffix_complete nm rest tail⟩

theorem after_first_line_irrelevant {c : Char} {nm : List Char}
    (h : nameHead c = true) (t : nm.all nameTail = true) (left right : List Char) :
    readSeal (['m','o','d',' ',c] ++ nm ++ [';','\n'] ++ left) =
    readSeal (['m','o','d',' ',c] ++ nm ++ [';','\n'] ++ right) := by
  have one := (read_seal_iff _).mpr ⟨c,nm,left,h,t,rfl⟩
  have two := (read_seal_iff _).mpr ⟨c,nm,right,h,t,rfl⟩
  exact one.trans two.symm

end I137Header662
