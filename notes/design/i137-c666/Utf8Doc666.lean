import DocExtent666

namespace Dots.I137.C666.DocJudge

private theorem low_not_or (x y v : UInt8)
    (high : y.toBitVec.getLsbD 7 = true) (low : v.toBitVec.getLsbD 7 = false) :
    x ||| y ≠ v := by
  intro eq
  have p := congrArg (fun z : UInt8 => z.toBitVec.getLsbD 7) eq
  rw [UInt8.toBitVec_or,BitVec.getLsbD_or,high,low] at p
  simp at p

theorem small_input_byte_character (c : Char) (v : UInt8)
    (lo : v.toBitVec.getLsbD 7 = false)
    (h : v ∈ String.utf8EncodeChar c) : c.toNat = v.toNat := by
  have positive := c.utf8Size_pos
  have top := c.utf8Size_le_four
  have splitSizes : c.utf8Size=1 ∨ c.utf8Size=2 ∨ c.utf8Size=3 ∨ c.utf8Size=4 := by omega
  rcases splitSizes with s|s|s|s
  · rw [String.utf8EncodeChar_eq_singleton s,List.mem_singleton] at h
    have max : c.toNat < 256 := by
      have t := (Char.utf8Size_eq_one_iff.mp s)
      rw [UInt32.le_iff_toNat_le] at t
      change c.val.toNat < 256
      have bound : (127 : UInt32).toNat = 127 := rfl
      omega
    rw [h,UInt32.toNat_toUInt8]
    change c.toNat = c.toNat % 256
    exact (Nat.mod_eq_of_lt max).symm
  · rw [String.utf8EncodeChar_eq_cons_cons s] at h
    rcases List.mem_cons.mp h with k|k
    · exact False.elim (low_not_or _ 192 v (by decide) lo k.symm)
    · exact False.elim (low_not_or _ 128 v (by decide) lo (List.mem_singleton.mp k).symm)
  · rw [String.utf8EncodeChar_eq_cons_cons_cons s] at h
    rcases List.mem_cons.mp h with k|k
    · exact False.elim (low_not_or _ 224 v (by decide) lo k.symm)
    · rcases List.mem_cons.mp k with k|k
      · exact False.elim (low_not_or _ 128 v (by decide) lo k.symm)
      · exact False.elim (low_not_or _ 128 v (by decide) lo (List.mem_singleton.mp k).symm)
  · rw [String.utf8EncodeChar_eq_cons_cons_cons_cons s] at h
    rcases List.mem_cons.mp h with k|k
    · exact False.elim (low_not_or _ 240 v (by decide) lo k.symm)
    · rcases List.mem_cons.mp k with k|k
      · exact False.elim (low_not_or _ 128 v (by decide) lo k.symm)
      · rcases List.mem_cons.mp k with k|k
        · exact False.elim (low_not_or _ 128 v (by decide) lo k.symm)
        · exact False.elim (low_not_or _ 128 v (by decide) lo (List.mem_singleton.mp k).symm)

theorem lf_byte_only_in_lf (c : Char) (h : (10 : UInt8) ∈ String.utf8EncodeChar c) :
    c = '\n' :=
  Char.toNat_inj.mp (small_input_byte_character c 10 (by decide) h)

theorem cr_byte_only_in_cr (c : Char) (h : (13 : UInt8) ∈ String.utf8EncodeChar c) :
    c = '\r' :=
  Char.toNat_inj.mp (small_input_byte_character c 13 (by decide) h)

def encode (s : List Char) : List UInt8 := s.flatMap String.utf8EncodeChar

def byteNewlineHead : List UInt8 → Bool
  | 13::10::_ | 10::_ => true
  | _ => false

def rawSplit : List UInt8 → List UInt8 × List UInt8
  | [] => ([],[])
  | b::bs =>
      if byteNewlineHead (b::bs) then ([],b::bs)
      else let p := rawSplit bs; (b::p.1,p.2)

theorem raw_split_append_plain (pre rest : List UInt8)
    (lf : 10 ∉ pre) (cr : 13 ∉ pre) :
    rawSplit (pre++rest) = (pre++(rawSplit rest).1,(rawSplit rest).2) := by
  induction pre with
  | nil => simp
  | cons b bs ih =>
    have nb₁ : b ≠ 10 := by intro e; exact lf (e ▸ List.mem_cons_self)
    have nb₂ : b ≠ 13 := by intro e; exact cr (e ▸ List.mem_cons_self)
    have force : byteNewlineHead (b::(bs++rest)) = false := by
      unfold byteNewlineHead
      split <;> simp_all
    have lf' : 10 ∉ bs := fun h => lf (.tail _ h)
    have cr' : 13 ∉ bs := fun h => cr (.tail _ h)
    simp [rawSplit,force,ih lf' cr']

private theorem encode_char_nonempty (c : Char) : String.utf8EncodeChar c ≠ [] := by
  have h := Char.utf8Size_pos c
  intro e
  have l := congrArg List.length e
  simp at l
  omega

theorem encoded_head_lf (s : List Char) : (encode s).head? = some 10 ↔ s.head? = some '\n' := by
  cases s with
  | nil => simp [encode]
  | cons c cs =>
    constructor
    · intro h
      have m : (10 : UInt8) ∈ String.utf8EncodeChar c := by
        cases e : String.utf8EncodeChar c with
        | nil => exact False.elim (encode_char_nonempty c e)
        | cons b bs =>
          simp [encode,e] at h
          cases h
          exact List.mem_cons_self
      simp [lf_byte_only_in_lf c m]
    · intro h
      have eq : c = '\n' := by simpa using h
      subst c
      rfl

theorem document_scan_matches_bytes (s : List Char) :
    rawSplit (encode s) =
      (encode (splitPhysical s).1,encode (splitPhysical s).2) := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    by_cases lf : c = '\n'
    · subst c
      rfl
    · by_cases cr : c = '\r'
      · subst c
        cases cs with
        | nil => rfl
        | cons c cs =>
          by_cases eq : c='\n'
          · subst c
            rfl
          · have nh : newlineHead ('\r'::c::cs) = false := by
              unfold newlineHead
              split <;> simp_all
            have bh : (encode (c::cs)).head? ≠ some 10 := by
              intro b
              have q := (encoded_head_lf (c::cs)).mp b
              exact eq (Option.some.inj q)
            have nhb : byteNewlineHead (13 :: encode (c::cs)) = false := by
              cases hf : encode (c::cs) with
              | nil => rfl
              | cons a rest =>
                have nqa : a ≠ 10 := by
                  intro e
                  exact bh (by simp [hf,e])
                unfold byteNewlineHead
                split <;> simp_all
            change rawSplit (13 :: encode (c::cs)) = _
            rw [rawSplit,ite_eq_right (by simp [nhb]),ih]
            simp [splitPhysical,nh,encode,show String.utf8EncodeChar '\r' = [13] from rfl]
      · have l : (10 : UInt8) ∉ String.utf8EncodeChar c :=
          fun h => lf (lf_byte_only_in_lf c h)
        have r : (13 : UInt8) ∉ String.utf8EncodeChar c :=
          fun h => cr (cr_byte_only_in_cr c h)
        have nh : newlineHead (c::cs) = false := by
          unfold newlineHead
          split <;> simp_all
        change rawSplit (String.utf8EncodeChar c ++ encode cs) = _
        rw [raw_split_append_plain _ _ l r,ih]
        simp [splitPhysical,nh,encode]

#print axioms small_input_byte_character
#print axioms lf_byte_only_in_lf
#print axioms cr_byte_only_in_cr
#print axioms raw_split_append_plain
#print axioms encoded_head_lf
#print axioms document_scan_matches_bytes
end Dots.I137.C666.DocJudge
