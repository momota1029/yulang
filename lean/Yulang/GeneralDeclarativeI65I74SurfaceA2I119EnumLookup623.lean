import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Goal622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

private def enumAt623 (f : File) (s : String) (i : Nat) : Option (Nat × String) :=
  match f[i]? with
  | some (Row.enum n t) => if n = s then some (i,t) else none
  | _ => none

private theorem enumAt_exact623 (f : File) (s : String) (j i : Nat) (t : String) :
    enumAt623 f s j = some (i,t) ↔ i = j ∧ f[j]? = some (.enum s t) := by
  unfold enumAt623
  cases h : f[j]? with
  | none => simp
  | some row =>
    cases row <;> simp
    case enum n v =>
      by_cases hns : n = s
      · simp [hns,eq_comm]
      · simp [hns]

private theorem enum_candidates_mem623 (f : File) (s : String) (w : Nat × String) :
    w ∈ (List.range f.length).filterMap (enumAt623 f s) ↔
      f[w.1]? = some (.enum s w.2) := by
  obtain ⟨i,t⟩ := w
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j,_,hj⟩
    obtain ⟨rfl,h⟩ := (enumAt_exact623 f s j i t).mp hj
    exact h
  · intro h
    have hi := (List.getElem?_eq_some_iff.mp h).choose
    exact ⟨i,List.mem_range.mpr hi,(enumAt_exact623 f s i i t).mpr ⟨rfl,h⟩⟩

private theorem enum_candidates_strict623 (f : File) (s : String) :
    ((List.range f.length).filterMap (enumAt623 f s)).Pairwise
      (fun (a b : Nat × String) => a.1 < b.1) := by
  apply List.pairwise_lt_range.filterMap _
  intro i j lt a ha b hb
  obtain ⟨ai,_⟩ := (enumAt_exact623 f s i a.1 a.2).mp ha
  obtain ⟨bj,_⟩ := (enumAt_exact623 f s j b.1 b.2).mp hb
  simpa [ai,bj] using lt

theorem enum_lookup_matches_authored_position623 (f : File) (s t : String) (i : Nat) :
    enumOf f s = some (i,t) ↔ UniqueEnumAt f s t i := by
  let cs := (List.range f.length).filterMap (enumAt623 f s)
  have swap : (fun j : Nat => match f[j]? with
      | some (Row.enum n tag) => if n == s then some (j,tag) else none
      | _ => none) = enumAt623 f s := by
    funext j
    cases h : f[j]? with
    | none => simp [enumAt623,h]
    | some row => cases row <;> simp [enumAt623,h]
  change (match (List.range f.length).filterMap (fun j : Nat => match f[j]? with
            | some (Row.enum n tag) => if n == s then some (j,tag) else none
            | _ => none) with
          | [r] => some r | _ => none) = some (i,t) ↔ UniqueEnumAt f s t i
  rw [swap]
  change (match cs with | [r] => some r | _ => none) = some (i,t) ↔ UniqueEnumAt f s t i
  constructor
  · intro h
    have eq : cs = [(i,t)] := by
      cases ec : cs with
      | nil => rw [ec] at h; contradiction
      | cons x xs =>
        cases xs with
        | nil => simpa [ec] using h
        | cons y ys => rw [ec] at h; contradiction
    have mem : (i,t) ∈ cs := by simp [eq]
    refine ⟨(enum_candidates_mem623 f s (i,t)).mp mem,?_⟩
    intro j
    cases he : f[j.val]? with
    | none => trivial
    | some row =>
      cases row <;> try trivial
      case enum n v =>
        intro e
        subst n
        have mem' : (j.val,v) ∈ cs := (enum_candidates_mem623 f s (j.val,v)).mpr he
        simpa [eq] using congrArg Prod.fst (List.mem_singleton.mp (eq ▸ mem'))
  · rintro ⟨hi,hu⟩
    have pi : (i,t) ∈ cs := (enum_candidates_mem623 f s (i,t)).mpr hi
    have strict := enum_candidates_strict623 f s
    have idxEq (j : Nat) (v : String) (mem : (j,v) ∈ cs) : j = i := by
      have hf := (enum_candidates_mem623 f s (j,v)).mp mem
      have jl := (List.getElem?_eq_some_iff.mp hf).choose
      have hj := hu ⟨j,jl⟩
      dsimp at hj
      rw [hf] at hj
      exact hj rfl
    cases ec : cs with
    | nil => simp [ec] at pi
    | cons a rest =>
      cases rest with
      | nil =>
        have h : a = (i,t) := (List.mem_singleton.mp (ec ▸ pi)).symm
        simp [h]
      | cons b bs =>
        have ha := idxEq a.1 a.2 (by simp [ec])
        have hb := idxEq b.1 b.2 (by simp [ec])
        change cs.Pairwise _ at strict
        rw [ec] at strict
        have lt := (List.pairwise_cons.mp strict).1 b (by simp)
        simp [ha,hb] at lt

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
