import Yulang.I140WrittenPathAllRows674

/-! The Nat output adapter to Common.Occurrence is injective on written
paths. It is not an authored family ID, hash, or resolution cache. -/
namespace Dots.I140.C674

private theorem pack_pos (ds : List Nat) : 0 < packDigits ds := by
  induction ds with
  | nil => decide
  | cons d ds ih => simp only [packDigits]; omega

private theorem pack_inj_bounded {ds es : List Nat}
    (hd : ∀ d ∈ ds, d < 1114113) (he : ∀ e ∈ es, e < 1114113)
    (h : packDigits ds = packDigits es) : ds = es := by
  induction ds generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons e es =>
      have z := pack_pos es
      change 1 = e + 1114113 * packDigits es at h
      omega
  | cons d ds ih =>
    cases es with
    | nil =>
      have z := pack_pos ds
      change d + 1114113 * packDigits ds = 1 at h
      omega
    | cons e es =>
      have ld := hd d (by simp)
      have le := he e (by simp)
      have eq := congrArg (fun x : Nat => x % 1114113) h
      simp only [packDigits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ld,
        Nat.mod_eq_of_lt le] at eq
      subst e
      change d + 1114113 * packDigits ds = d + 1114113 * packDigits es at h
      have tail : packDigits ds = packDigits es := by omega
      exact congrArg (d :: ·) (ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        (fun x hx => he x (List.mem_cons_of_mem _ hx)) tail)

private theorem char_digit_bounded (c : Char) : c.toNat+1 < 1114113 := by
  have h : c.toNat < 1114112 := by
    rcases c.valid with a | ⟨_,a⟩
    · change c.toNat < 55296 at a
      omega
    · exact a
  omega

private theorem pathDigits_bounded (ps : Path) : ∀ d ∈ pathDigits ps, d < 1114113 := by
  induction ps with
  | nil => simp [pathDigits]
  | cons s ss ih =>
    intro d hd
    simp only [pathDigits,List.mem_append,List.mem_cons] at hd
    rcases hd with ha | rfl | ht
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
      exact char_digit_bounded c
    · decide
    · exact ih d ht

private def splitSegment : List Nat → List Nat × List Nat
  | [] => ([],[])
  | 0 :: xs => ([],xs)
  | Nat.succ d :: xs => (Nat.succ d :: (splitSegment xs).1,(splitSegment xs).2)

private theorem separated (cs : List Char) (tail : List Nat) :
    splitSegment (cs.map (fun c => c.toNat+1) ++ 0 :: tail) =
      (cs.map (fun c => c.toNat+1),tail) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,List.cons_append,splitSegment,ih]

private theorem char_map_inj {cs ds : List Char}
    (h : cs.map (fun c => c.toNat+1) = ds.map (fun c => c.toNat+1)) : cs = ds := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all
  | cons c cs ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      simp only [List.map_cons,List.cons.injEq] at h
      have hd : c = d := Char.toNat_inj.mp (by omega)
      rw [hd,ih h.2]

theorem pathDigits_injective : Function.Injective pathDigits := by
  intro ps qs eq
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      have z : q.toList.map (fun c => c.toNat+1) ++ 0 :: pathDigits qs = [] := eq.symm
      simp at z
  | cons p ps ih =>
    cases qs with
    | nil =>
      have z : p.toList.map (fun c => c.toNat+1) ++ 0 :: pathDigits ps = [] := eq
      simp at z
    | cons q qs =>
      have part := congrArg splitSegment eq
      change splitSegment (p.toList.map (fun c => c.toNat+1) ++ 0 :: pathDigits ps) =
        splitSegment (q.toList.map (fun c => c.toNat+1) ++ 0 :: pathDigits qs) at part
      rw [separated,separated,Prod.mk.injEq] at part
      rw [String.toList_injective (char_map_inj part.1),ih part.2]

theorem familyHead_path_exact (p q : Path) (a b : String) :
    familyHead p a = familyHead q b ↔ p ++ [a] = q ++ [b] := by
  constructor
  · intro h
    exact pathDigits_injective (pack_inj_bounded (pathDigits_bounded _) (pathDigits_bounded _)
      (congrArg Prod.fst h))
  · intro h
    unfold familyHead
    rw [h]

end Dots.I140.C674
