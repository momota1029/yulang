import Utf8Doc666

namespace Dots.I137.C666.DocJudge

def byteHyphen (x : UInt8) : Bool := x == 45
def byteHorizontal (x : UInt8) : Bool := x == 32 || x == 9

private theorem no_ascii_byte_unless (c k : Char) (b : UInt8)
    (hl : b.toBitVec.getLsbD 7 = false) (same : b.toNat = k.toNat) (diff : c ≠ k) :
    b ∉ String.utf8EncodeChar c := by
  intro observed
  apply diff
  exact Char.toNat_inj.mp ((small_input_byte_character c b hl observed).trans same)

private theorem split_tokenized_prefix (p : UInt8 → Bool) (owned rest : List UInt8)
    (h : owned.all p = true) :
    (owned++rest).takeWhile p = owned++rest.takeWhile p ∧
    (owned++rest).dropWhile p = rest.dropWhile p := by
  induction owned with
  | nil => simp
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp [h.1,(ih h.2).1,(ih h.2).2]

private theorem prefix_when_head_is_not (p : UInt8 → Bool) (chunk rest : List UInt8)
    (nonempty : chunk ≠ []) (none : chunk.all (fun c => !p c) = true) :
    (chunk++rest).takeWhile p = [] ∧ (chunk++rest).dropWhile p = chunk++rest := by
  cases chunk with
  | nil => contradiction
  | cons c cs =>
    have h : p c = false := by
      simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at none
      exact none.1
    simp [h]

theorem char_encoding_nonempty (c : Char) : String.utf8EncodeChar c ≠ [] := by
  intro e
  have p := Char.utf8Size_pos c
  have h := congrArg List.length e
  simp at h
  omega

/-- For a byte/character prefix predicate admitting only the selected
ASCII units, the maximal prefix and raw suffix are preserved by encoding. -/
theorem encode_selected_prefix (pc : Char → Bool) (pb : UInt8 → Bool)
    (agrees : ∀ c, (String.utf8EncodeChar c).all
      (fun b => (pb b == pc c)) = true) (source : List Char) :
    (encode source).takeWhile pb = encode (source.takeWhile pc) ∧
    (encode source).dropWhile pb = encode (source.dropWhile pc) := by
  induction source with
  | nil => simp [encode]
  | cons c cs ih =>
    have es : encode (c::cs) = String.utf8EncodeChar c ++ encode cs := rfl
    rw [es]
    by_cases h : pc c = true
    · have yes : (String.utf8EncodeChar c).all pb = true := by simpa [h] using agrees c
      have eq := split_tokenized_prefix pb (String.utf8EncodeChar c) (encode cs) yes
      rw [eq.1,eq.2,ih.1,ih.2]
      simp [h,encode]
    · have no : (String.utf8EncodeChar c).all (fun c => !pb c) = true := by
        have hf : pc c = false := Bool.eq_false_iff.mpr h
        simpa [hf] using agrees c
      have eq := prefix_when_head_is_not pb (String.utf8EncodeChar c) (encode cs)
        (char_encoding_nonempty c) no
      rw [eq.1,eq.2]
      simp [h,encode]

theorem hyphen_codec_agrees (c : Char) :
    (String.utf8EncodeChar c).all (fun b => byteHyphen b == hyphen c) = true := by
  by_cases h : c = '-'
  · subst c
    rfl
  · have no := no_ascii_byte_unless c '-' 45 (by decide) rfl h
    simp only [List.all_eq_true]
    intro v hv
    have hn : v ≠ 45 := fun e => no (e ▸ hv)
    rw [byteHyphen,hyphen,beq_eq_false_iff_ne.mpr hn,beq_eq_false_iff_ne.mpr h]
    rfl

theorem horizontal_codec_agrees (c : Char) :
    (String.utf8EncodeChar c).all (fun b => byteHorizontal b == horizontal c) = true := by
  by_cases sp : c = ' '
  · subst c
    rfl
  · by_cases tab : c = '\t'
    · subst c
      rfl
    · have noS := no_ascii_byte_unless c ' ' 32 (by decide) rfl sp
      have noT := no_ascii_byte_unless c '\t' 9 (by decide) rfl tab
      simp only [List.all_eq_true]
      intro v hv
      have nS : v ≠ 32 := fun e => noS (e ▸ hv)
      have nT : v ≠ 9 := fun e => noT (e ▸ hv)
      rw [byteHorizontal,horizontal,beq_eq_false_iff_ne.mpr nS,beq_eq_false_iff_ne.mpr nT,
        beq_eq_false_iff_ne.mpr sp,beq_eq_false_iff_ne.mpr tab]
      rfl

theorem newline_codec_agrees (xs : List Char) : byteNewlineHead (encode xs) = newlineHead xs := by
  cases xs with
  | nil => rfl
  | cons c cs =>
    by_cases h : c = '\n'
    · subst c; rfl
    · by_cases cr : c = '\r'
      · subst c
        cases cs with
        | nil => rfl
        | cons d ds =>
          by_cases lf : d = '\n'
          · subst d; rfl
          · have e : (encode (d::ds)).head? ≠ some 10 := by
              intro got
              exact lf (Option.some.inj ((encoded_head_lf (d::ds)).mp got))
            change byteNewlineHead (13 :: encode (d::ds)) = newlineHead ('\r'::d::ds)
            have rhs : newlineHead ('\r'::d::ds) = false := by
              unfold newlineHead
              split <;> simp_all
            rw [rhs]
            cases b : encode (d::ds) with
            | nil => rfl
            | cons a as =>
              have ne : a ≠ 10 := by intro q; exact e (by simp [b,q])
              unfold byteNewlineHead
              split <;> simp_all
      · have rhs : newlineHead (c::cs) = false := by
          unfold newlineHead
          split <;> simp_all
        rw [rhs]
        change byteNewlineHead (String.utf8EncodeChar c ++ encode cs) = false
        cases b : String.utf8EncodeChar c with
        | nil => exact False.elim (char_encoding_nonempty c b)
        | cons a as =>
          have n1 : a ≠ 10 := by
            intro e
            have t : (10 : UInt8) ∈ String.utf8EncodeChar c := by simp [b,e]
            exact h (lf_byte_only_in_lf c t)
          have n2 : a ≠ 13 := by
            intro e
            have t : (13 : UInt8) ∈ String.utf8EncodeChar c := by simp [b,e]
            exact cr (cr_byte_only_in_cr c t)
          unfold byteNewlineHead
          split <;> simp_all

theorem strict_suffix_on_bytes (s : List Char) :
    byteNewlineHead ((encode s).dropWhile byteHorizontal) = strictOpenSuffix s := by
  rw [(encode_selected_prefix horizontal byteHorizontal horizontal_codec_agrees s).2]
  exact newline_codec_agrees _

theorem all_taken_hyphens (source : List Char) :
    (source.takeWhile hyphen).all hyphen = true := by
  induction source with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : hyphen c=true <;> simp [h,ih]

theorem ascii_hyphen_count (xs : List Char) (h : xs.all hyphen = true) :
    (encode xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have eq : c = '-' := by simpa [hyphen] using h.1
    subst c
    change (45 :: encode cs).length = _
    simp [ih h.2]

theorem run_lengths_on_bytes (source : List Char) :
    ((encode source).takeWhile byteHyphen).length = (source.takeWhile hyphen).length := by
  rw [(encode_selected_prefix hyphen byteHyphen hyphen_codec_agrees source).1]
  exact ascii_hyphen_count _ (all_taken_hyphens source)

def fromBytePrefix (raw : List UInt8) (origin : Nat) (pos : Position) : Option Marker :=
  let run := (raw.takeWhile byteHyphen).length
  let suffix := raw.dropWhile byteHyphen
  if pos = .nonStatement then none
  else if 3 ≤ run then
    if run = 3 ∧ isStart pos = true ∧ byteNewlineHead (suffix.dropWhile byteHorizontal) = true
    then some ⟨.blockOpen,origin,origin+3⟩ else none
  else if run = 2 then some ⟨.line,origin,origin+2⟩ else none

/-- Raw maximal-run classification and strict suffix validation agree
for all Unicode scalars; in particular a Unicode dash doesn't count as
an ASCII marker, nor does its encoding contain an ASCII one. -/
theorem byte_judge_agrees (s : List Char) (origin : Nat) (pos : Position) :
    fromBytePrefix (encode s) origin pos = full s origin pos := by
  rw [fromBytePrefix,run_lengths_on_bytes,
    (encode_selected_prefix hyphen byteHyphen hyphen_codec_agrees s).2, strict_suffix_on_bytes]
  rfl

theorem owned_hyphens_validation_agrees (xs : List Char) :
    (encode xs).all byteHyphen = xs.all hyphen := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : hyphen c = true
    · have y : (String.utf8EncodeChar c).all byteHyphen = true := by
        simpa [h] using hyphen_codec_agrees c
      change (String.utf8EncodeChar c ++ encode cs).all byteHyphen = (c::cs).all hyphen
      simp [List.all_append,y,h,ih]
    · have hf : hyphen c = false := Bool.eq_false_iff.mpr h
      have n : (String.utf8EncodeChar c).all byteHyphen = false := by
        cases e : String.utf8EncodeChar c with
        | nil => exact False.elim (char_encoding_nonempty c e)
        | cons v vs =>
          have he := hyphen_codec_agrees c
          simp only [e,List.all_cons,Bool.and_eq_true,hf] at he
          have nv : byteHyphen v = false := by simpa using he.1
          simp [nv]
      simp [encode,List.all_append,n,hf]

def partsFromBytes (owned rest : List UInt8) (origin : Nat) (pos : Position) :
    Option Match :=
  if owned.all byteHyphen then
    (fromBytePrefix (owned++rest) origin pos).map
      (fun m => ⟨m,m.stop-m.start-owned.length⟩)
  else none

theorem parts_agree_on_utf8 (owned rest : List Char) (origin : Nat) (pos : Position) :
    partsFromBytes (encode owned) (encode rest) origin pos = byParts owned rest origin pos := by
  by_cases h : owned.all hyphen = true
  · have eq : encode owned ++ encode rest = encode (owned++rest) := by simp [encode]
    rw [partsFromBytes,owned_hyphens_validation_agrees,ite_eq_left h,
      ascii_hyphen_count owned h,eq,byte_judge_agrees,parts_exact _ _ _ _ h]
  · have hf : owned.all hyphen = false := Bool.eq_false_iff.mpr h
    rw [non_hyphen_owned_rejected _ _ _ _ hf]
    simp [partsFromBytes,owned_hyphens_validation_agrees,hf]

#print axioms char_encoding_nonempty
#print axioms encode_selected_prefix
#print axioms hyphen_codec_agrees
#print axioms horizontal_codec_agrees
#print axioms newline_codec_agrees
#print axioms strict_suffix_on_bytes
#print axioms all_taken_hyphens
#print axioms ascii_hyphen_count
#print axioms run_lengths_on_bytes
#print axioms byte_judge_agrees
#print axioms owned_hyphens_validation_agrees
#print axioms parts_agree_on_utf8

end Dots.I137.C666.DocJudge
