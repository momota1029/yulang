import Fresh.ScalarBackward

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
open Independent

abbrev Answer := Route × Scalar
def prefixCall (j : Nat) (s : Signature) (ans : Answer) : Answer :=
  ((j,s)::ans.1,ans.2)

def testRoute (t : Profiles) (env : Env) (b : Uses []) (r : Route) : Option Answer :=
  if permits t r then (run env b r).map (r,·) else none

def firstRoute (t env) (b : Uses []) := b.routes.findSome? (testRoute t env b)

theorem first_fits (t env b) :
    (firstRoute t env b).isSome = true ↔ (backward t b).need.Fits env := by
  rw [backward_exact,firstRoute]
  constructor
  · intro found
    obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨_,r,_,_,hit,_⟩ := List.findSome?_eq_some_iff.mp eq
    unfold testRoute at hit
    split at hit
    next ok =>
      obtain ⟨c,h,_⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨r,ok,c,h⟩
    contradiction
  · rintro ⟨r,ok,c,hit⟩
    rw [← Option.ne_none_iff_isSome]
    intro no
    have bad := List.findSome?_eq_none_iff.mp no r (route env b r hit)
    simp [testRoute,ok,hit] at bad

def branch (t : Profiles) (env : Env) (b : Uses []) (i j : Nat)
    (c : Option Scalar) (s : Signature) : Option Answer :=
  if s ∈ offered t j ∧ c = some s.arg then
    (firstRoute t (save env i s.out) b).map (prefixCall j s)
  else none

private theorem branch_eq (t env b i j a s) :
    (b.routes.map fun r => (j,s)::r).findSome? (testRoute t env (.invoke i j a b)) =
    branch t env b i j (check env a) s := by
  rw [List.findSome?_map,branch]
  split
  next yes =>
    rw [firstRoute,List.map_findSome?]
    congr 1
    funext r
    simp only [Function.comp_apply,testRoute,permits_cons,yes.1,true_and,run,yes.2,↓reduceIte]
    cases permits t r <;> cases run (save env i s.out) b r <;> rfl
  next no =>
    apply List.findSome?_eq_none_iff.mpr
    intro r _
    simp only [Function.comp_apply,testRoute,permits_cons,run,true_and]
    split
    next pos => rw [ite_eq_right (fun h => no ⟨pos.1,h⟩)]; rfl
    rfl

theorem first_invoke (t env b i j a) :
    firstRoute t env (.invoke i j a b) =
      signatures.findSome? (branch t env b i j (check env a)) := by
  rw [firstRoute,Uses.routes]
  generalize signatures = xs
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [List.flatMap_cons,List.findSome?_append,branch_eq,ih,List.findSome?_cons]
    cases branch t env b i j (check env a) s <;> rfl

theorem first_let (t env b i a) :
    firstRoute t env (.letVal i a b) =
      (check env a).bind fun c => firstRoute t (save env i c) b := by
  rw [firstRoute,Uses.routes]
  cases h : check env a with
  | none =>
    apply List.findSome?_eq_none_iff.mpr
    intro r _
    simp [testRoute,run,h]
  | some c =>
    rw [Option.bind_some,firstRoute]
    congr 1
    funext r
    simp [testRoute,run,h]

theorem branch_fits (t env b i j c s) :
    (branch t env b i j (some c) s).isSome = true ↔
      viable t j ((backward t b).need.allow i) c s = true ∧
        ((backward t b).need.clear i).Fits env := by
  simp only [branch,viable,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq]
  split
  next yes => simp [yes.1,yes.2,first_fits,Needs.save_fits,and_comm]
  next no => simp [no]

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
