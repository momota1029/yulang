import Yulang.GeneralDeclarativeI65I74SurfaceS2Lower576

/-! The scoped compiler cannot silently choose among receiver origins.
This is a consequence of the original syntax facts, not an added premise
of the frozen S2 goal or a claim about implementation selection. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Coherence576
open Items576 Raw576

private theorem type_names_no_duplicate {f : File} (sc : SyntaxScope f) :
    (TypeNames f).Nodup := by
  unfold SyntaxScope at sc
  simp only [Bool.and_eq_true_iff] at sc
  exact (of_decide_eq_true sc.1.1.1.2).1

theorem written_enum_owner_unique {f : File} {i j : Nat} {n a b : String}
    (sc : SyntaxScope f) (hi : EnumAt f i n a) (hj : EnumAt f j n b) : i = j := by
  have nd := type_names_no_duplicate sc
  unfold TypeNames List.Nodup at nd
  have pair := List.pairwise_filterMap.mp nd
  have distinct : ∀ {x y : Nat} {aa bb : String},
      EnumAt f x n aa → EnumAt f y n bb → x < y → False := by
    intro x y aa bb hx hy hlt
    obtain ⟨s,hs,tag⟩ := original_get_row hx
    obtain ⟨t,ht,tag'⟩ := original_get_row hy
    obtain ⟨xb,hxs⟩ := List.getElem?_eq_some_iff.mp hs
    obtain ⟨yb,hyt⟩ := List.getElem?_eq_some_iff.mp ht
    have rel := pair.rel_getElem_of_lt xb yb hlt
    rw [hxs,hyt] at rel
    exact rel n (by simp only [tag]) n (by simp only [tag']) rfl
  by_cases h : i = j
  · exact h
  · rcases Nat.lt_or_gt_of_ne h with e | e
    · exact False.elim (distinct hi hj e)
    · exact False.elim (distinct hj hi e)

def isRecursive (s : Located Statement) : Bool :=
  match s.value with
  | .recursive _ => true
  | _ => false

private theorem at_most_one_recursive_row {f : File} (sc : SyntaxScope f) :
    (f.statements.filter isRecursive).length ≤ 1 := by
  unfold SyntaxScope at sc
  simp only [Bool.and_eq_true_iff] at sc
  exact of_decide_eq_true sc.1.2

theorem written_recursive_owner_unique {f : File} {i j : Nat} {r s : RecBinder}
    (sc : SyntaxScope f) (hi : RecAt f i r) (hj : RecAt f j s) : i = j := by
  have hcount := at_most_one_recursive_row sc
  have restrict : (f.statements.filter isRecursive).Pairwise (fun _ _ => False) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj horder
    omega
  have every := List.pairwise_filter.mp restrict
  have distinct : ∀ {x y : Nat} {rr ss : RecBinder},
      RecAt f x rr → RecAt f y ss → x < y → False := by
    intro x y rr ss hx hy hlt
    obtain ⟨a,ha,atag⟩ := original_get_row hx
    obtain ⟨b,hb,btag⟩ := original_get_row hy
    obtain ⟨xb,hxa⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨yb,hyb⟩ := List.getElem?_eq_some_iff.mp hb
    have rel := every.rel_getElem_of_lt xb yb hlt
    rw [hxa,hyb] at rel
    exact rel (by simp [isRecursive,atag]) (by simp [isRecursive,btag])
  by_cases h : i = j
  · exact h
  · rcases Nat.lt_or_gt_of_ne h with e | e
    · exact False.elim (distinct hi hj e)
    · exact False.elim (distinct hj hi e)

theorem actual_item_origin_unique {f : File} {q : Nat} {c : Call} {x y : ItemOrigin}
    (sc : SyntaxScope f) (h : WrittenItem f q c x) (k : WrittenItem f q c y) : x = y := by
  cases hc : c.item.value <;> cases x <;> cases y <;>
    simp only [WrittenItem,hc] at h k <;> try contradiction
  case variant.writtenEnum.writtenEnum n tag i a b j e d =>
    obtain ⟨rfl,rfl,ha,_⟩ := h
    obtain ⟨rfl,rfl,hb,_⟩ := k
    congr 1
    exact written_enum_owner_unique sc ha hb
  case recCall.earlierReturn.earlierReturn n arg i a p k₀ j b q k₁ =>
    obtain ⟨rfl,rfl,_,_,r,hr,_,hpr⟩ := h
    obtain ⟨rfl,rfl,_,_,s,hs,_,hqs⟩ := k
    have own := written_recursive_owner_unique sc hr hs
    subst j
    have same := Statement.recursive.inj (Option.some.inj (hr.symm.trans hs))
    subst s
    rw [←hpr,←hqs]

theorem computed_item_origin_is_the_only_original_one {f : File} {q : Nat} {c : Call}
    (sc : SyntaxScope f) (hc : CallAt f q c) (a : ItemOrigin) :
    itemOrigin f q c = some a ↔ WrittenItem f q c a := by
  obtain ⟨b,hb,hw⟩ := itemOrigin_exact sc hc
  rw [hb]
  constructor
  · intro h
    rwa [←Option.some.inj h]
  · intro h
    exact congrArg some (actual_item_origin_unique sc hw h)

/-- An exact tape factors through the original finite source operations.
This identity needs no successful election and is useful for replay. -/
theorem lower_exact_tape_read_formula {f : File} {q : Nat} {c : Call} {t : Tape}
    (ht : ExactTape f q c t) :
    Lower576.lower t = (itemOrigin f q c).map (Lower576.fromOrigin f q c) := by
  have hcall := ht.actualCall.2
  cases got : t.atStatement t.callOwner with
  | none => simp [got] at hcall
  | some s =>
    have w : s.value = .invocation c := by
      simpa only [got,Option.map_some,Option.some.injEq] using hcall
    have got' : t.atStatement q = some s := by simpa only [ht.actualCall.1] using got
    simp only [Lower576.lower,Source576.fileFromTape_exact ht,Option.bind_some,ht.actualCall.1,got',w]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Coherence576
