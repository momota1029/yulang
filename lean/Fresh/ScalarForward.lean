import Fresh.ScalarFirst

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local

/-- Reconstruct exactly one route. A call uses its checked input and
    the output mask recorded by the backward pass. -/
def forward (t : Profiles) (env : Env) : Uses [] → List Mask → Option Answer
  | .result i, [] => (env i).map ([],·)
  | .letVal i a b, ms => (check env a).bind fun c => forward t (save env i c) b ms
  | .invoke i j a b, m::ms =>
    (check env a).bind fun c =>
      (signatures.find? (viable t j m c)).bind fun s =>
        (forward t (save env i s.out) b ms).map (prefixCall j s)
  | _,_ => none

def twoPass (t env b) := forward t env b (backward t b).outputs

private theorem first_viable (t env b i j c) (xs : List Signature) :
    ((xs.find? (viable t j ((backward t b).need.allow i) c)).bind fun s =>
      (firstRoute t (save env i s.out) b).map (prefixCall j s)) =
    xs.findSome? (branch t env b i j (some c)) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [List.find?_cons,List.findSome?_cons]
    cases h : viable t j ((backward t b).need.allow i) c s with
    | false =>
      have miss : branch t env b i j (some c) s = none := by
        rw [← Option.not_isSome_iff_eq_none,branch_fits,h]
        simp
      rw [miss]; exact ih
    | true =>
      have yes : s ∈ offered t j ∧ some c = some s.arg := by
        simp only [viable,Bool.and_eq_true,decide_eq_true_eq] at h
        exact ⟨h.1.1,congrArg some h.1.2⟩
      change (firstRoute t (save env i s.out) b).map (prefixCall j s) = _
      rw [← show branch t env b i j (some c) s =
          (firstRoute t (save env i s.out) b).map (prefixCall j s) by
            rw [branch,ite_eq_left yes]]
      cases hit : branch t env b i j (some c) s with
      | some => rfl
      | none =>
        symm
        apply List.findSome?_eq_none_iff.mpr
        intro u _
        rw [← Option.not_isSome_iff_eq_none,branch_fits]
        intro ok
        have bad := (branch_fits ..).mpr ⟨h,ok.2⟩
        rw [hit] at bad; contradiction

theorem twoPass_eq (t env b) : twoPass t env b = firstRoute t env b := by
  unfold twoPass
  induction b generalizing env with
  | result i =>
    change (env i).map ([],·) = [([] : Route)].findSome? _
    rw [List.findSome?_cons,testRoute,ite_eq_left (show Independent.permits t [] = true from rfl)]
    rw [run]
    cases env i <;> rfl
  | letVal i a b ih =>
    rw [first_let]
    simp only [forward,backward,ih]
  | invoke i j a b ih =>
    rw [first_invoke]
    simp only [backward,forward,ih]
    cases h : check env a with
    | some c => exact first_viable ..
    | none =>
      symm
      apply List.findSome?_eq_none_iff.mpr
      intro s _
      simp [branch]
  | apply =>
    symm
    apply List.findSome?_eq_none_iff.mpr
    intro r _
    cases r <;> simp [testRoute,run]
  | call _ i => exact Fin.elim0 i

theorem twoPass_exists (t env b) :
    (twoPass t env b).isSome = true ↔ Possible t env b := by
  rw [twoPass_eq,first_fits,backward_exact]

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
