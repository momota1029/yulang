import Yulang.GeneralDeclarativeI65I74SurfaceA2I119FixtureData622
import Init.Data.String.Lemmas.Intercalate
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

def CleanBlock622 : List Char → Prop
  | [] => True
  | [x] => x ≠ '\n'
  | x :: y :: ys => (x ≠ '\n' ∨ y ≠ '\n') ∧ CleanBlock622 (y :: ys)

private def cleanBlockDec622 : (xs : List Char) → Decidable (CleanBlock622 xs)

  | [] => isTrue trivial
  | [x] => inferInstanceAs (Decidable (x ≠ '\n'))
  | x :: y :: ys =>
    letI : Decidable (CleanBlock622 (y::ys)) := cleanBlockDec622 (y::ys)
    inferInstanceAs (Decidable ((x ≠ '\n' ∨ y ≠ '\n') ∧ CleanBlock622 (y::ys)))

instance (xs : List Char) : Decidable (CleanBlock622 xs) := cleanBlockDec622 xs

private abbrev dbl622 : List Char := ['\n','\n']

private theorem divide_block (p : List Char) (hp : CleanBlock622 p) (n : Nat) (tail rev : List Char) :
    divide (p.length + (n+1)) dbl622 (p ++ dbl622 ++ tail) rev =
    (rev.reverse ++ p) :: divide n dbl622 tail [] := by
  induction p generalizing rev with
  | nil =>
    simp [divide, dbl622]
  | cons x xs ih =>
    have resume : CleanBlock622 xs := by
      cases xs with
      | nil => trivial
      | cons y ys => exact hp.2
    have test : (((x::xs) ++ dbl622 ++ tail).take 2 == dbl622) = false := by
      cases xs with
      | nil =>
        have hx : x ≠ '\n' := hp
        simp [dbl622,hx]
      | cons y ys =>
        change (_ ∨ _) ∧ _ at hp
        rcases hp.1 with hx|hy
        · simp [dbl622,hx]
        · simp [dbl622,hy]
    have fuel : (x::xs).length + (n+1) = (xs.length+(n+1))+1 := by simp; omega
    simp only [List.cons_append] at test ⊢
    rw [fuel,divide]
    simp only [show dbl622.length = 2 from rfl,test,Bool.false_eq_true,ite_false]
    rw [ih resume (x::rev)]
    simp [List.reverse_cons,List.append_assoc]

private theorem divide_final (p : List Char) (hp : CleanBlock622 p) (n : Nat) (rev : List Char) :
    divide (p.length + n) dbl622 p rev = [rev.reverse ++ p] := by
  induction p generalizing rev with
  | nil =>
    cases n <;> simp [divide]
  | cons x xs ih =>
    have resume : CleanBlock622 xs := by
      cases xs with
      | nil => trivial
      | cons y ys => exact hp.2
    have test : ((x::xs).take 2 == dbl622) = false := by
      cases xs with
      | nil => simp [dbl622]
      | cons y ys =>
        change (_ ∨ _) ∧ _ at hp
        rcases hp.1 with hx|hy
        · simp [dbl622,hx]
        · simp [dbl622,hy]
    have fuel : (x::xs).length + n = (xs.length+n)+1 := by simp; omega
    rw [fuel,divide]
    simp only [show dbl622.length = 2 from rfl,test,Bool.false_eq_true,ite_false]
    rw [ih resume (x::rev)]
    simp [List.reverse_cons,List.append_assoc]

private theorem divide_intercalated (blocks : List (List Char)) (hn : blocks ≠ [])
    (hclean : ∀ b ∈ blocks, CleanBlock622 b)
    (fuel : Nat) (enough : (List.intercalate dbl622 blocks).length ≤ fuel) :
    divide fuel dbl622 (List.intercalate dbl622 blocks) [] = blocks := by
  induction blocks generalizing fuel with
  | nil => contradiction
  | cons a xs ih =>
    have ha := hclean a (by simp)
    cases xs with
    | nil =>
      simp only [List.intercalate_singleton] at enough ⊢
      have eq : fuel = a.length + (fuel-a.length) := by omega
      rw [eq,divide_final a ha]
      rfl
    | cons b bs =>
      rw [List.intercalate_cons_cons] at enough ⊢
      have hlen : (a ++ dbl622 ++ List.intercalate dbl622 (b::bs)).length =
          a.length + 2 + (List.intercalate dbl622 (b::bs)).length := by
        simp [dbl622]; omega
      rw [hlen] at enough
      let n := fuel-(a.length+1)
      have hn' : fuel = a.length + (n+1) := by dsimp [n]; omega
      have en : (List.intercalate dbl622 (b::bs)).length ≤ n := by dsimp [n]; omega
      rw [hn',divide_block a ha]
      simp only [List.reverse_nil,List.nil_append]
      rw [ih (by simp) (fun x hm => hclean x (List.mem_cons_of_mem _ hm)) n en]

theorem split_all_good_blocks622 (strs : List String) (hn : strs ≠ [])
    (good : ∀ s ∈ strs, CleanBlock622 s.toList) :
    splitAll (String.intercalate "\n\n" strs) "\n\n" = strs := by
  have same : (String.intercalate "\n\n" strs).toList =
      List.intercalate dbl622 (strs.map String.toList) := by rw [String.toList_intercalate]; rfl
  unfold splitAll
  rw [same]
  change List.map String.ofList (divide (List.intercalate dbl622 (strs.map String.toList)).length
    dbl622 (List.intercalate dbl622 (strs.map String.toList)) []) = strs
  have hm : strs.map String.toList ≠ [] := by simpa using hn
  have gh : ∀ b ∈ strs.map String.toList, CleanBlock622 b := by
    intro b hb
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
    exact good s hs
  rw [divide_intercalated _ hm gh _ (Nat.le_refl _)]
  simp [List.map_map,Function.comp_def]

theorem trailing_lf_frames622 (s : String) : unframe (s ++ "\n") "" "\n" = some s := by
  simp [unframe,stripListPrefix,String.toList_append,List.reverse_append]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
