import Fresh.EffectOpenSolve

/-! A resolved one-arm case exercises the whole path. The two
    payloads may have any names. Coverage depends only on the tag. -/
namespace Fresh.Effect.Branch.Open
open Interval
variable {n : Nat}

def one (t : String) (body : Term n) (d : Ty) :=
  plan (.casesOf (.var 0) (.cons (.tag t .bind) body none .nil)) {vars := [d]}

theorem one_limit (t i) (body : Term n) :
    (one t body (.var i)).limits =
      (plan body {vars := [.bound (.tag t .bind) (.visible (.var i) (.var i)),.var i]}).limits ++
      [⟨.var i,[.tag t .bind]⟩] := by
  change ((_ ++ [Test.closed (.miss (.tag t .bind) (.var i))]).flatMap Test.limits) = _
  rw [List.flatMap_append]
  rfl

theorem one_tag (t i θ) :
    (one (n := n) t (.var 0) (.var i)).limits.all (Limit.accepts θ) = true ↔
      ∀ p ∈ θ i, tag p = some t := by
  change ([⟨Ty.var i,[Pat.tag t .bind]⟩] : List Limit).all (Limit.accepts θ) = true ↔ _
  rw [List.all_cons,List.all_nil,Bool.and_true,Limit.tag_only]
  rfl

theorem one_payload (t i j) :
    (one (n := n) t (.var 0) (together t i j)).out.vals.reduce = .plus (.var i) (.var j) := by
  let d := together t i j
  change Ty.reduce (.plus (.bound (.tag t .bind) (.visible d d)) (.fixed [])) = _
  simp [Ty.reduce,Ty.select,Ty.live,d,together,Ty.union,Ty.project]

theorem one_covered (t i j) :
    (one (n := n) t (.var 0) (together t i j)).limits = [] := by
  change Limit.infer (.miss (.tag t .bind) (together t i j)) ++ [] = []
  simp [Limit.infer,Ty.reduce,together,Ty.union,Ty.exclude,Ty.omitTag,Limit.collect]

theorem one_demands (t i j names θ x y) (l : names i = some x) (r : names j = some y) :
    (one (n := n) t (.isZero (.var 0)) (together t i j)).generate names θ =
      needs names θ (.fixed booleans) .boolean ++
        [.le x (.atom .int),.le y (.atom .int)] := by
  let d := together t i j
  change (needs names θ (.fixed booleans) .boolean ++
    (needs names θ (.bound (.tag t .bind) (.visible d d)) .integer ++ [])) = _
  simp [needs,window,Use.generate,Ty.reduce,Ty.select,Ty.live,d,together,Ty.union,
    Ty.project,Ty.lower,l,r,Kind.upper]

theorem one_accepts (t i j names a base v ρ) :
    (∃ out, (one (n := n) t (.var 0) (together t i j)).infer names a base [] v = some out ∧
      Center.Admits v out ρ) ↔ Center.Satisfies v base ρ := by
  rw [Plan.principal,Plan.Solution,one_covered]
  have e : (one (n := n) t (.var 0) (together t i j)).generate names a.vals =
      needs names a.vals (.fixed booleans) .boolean := by rfl
  simp only [Plan.system,e,Center.Satisfies,List.forall_mem_append]
  simp [demands,needs,Use.generate,window,Ty.reduce,Ty.lower,Ty.read,booleans,
    primitive,Kind.upper,Center.Meaning,Named.eval,Center.Le]

theorem one_integer (t i j names a base v ρ x y) (l : names i = some x) (r : names j = some y) :
    (∃ out, (one (n := n) t (.isZero (.var 0)) (together t i j)).infer names a base [] v =
      some out ∧ Center.Admits v out ρ) ↔
      Center.Satisfies v base ρ ∧ Center.Le v (Named.eval ρ x) (.atom .int) ∧
        Center.Le v (Named.eval ρ y) (.atom .int) := by
  have e : (one (n := n) t (.isZero (.var 0)) (together t i j)).limits = [] :=
    one_covered (n := n) t i j
  rw [Plan.principal,Plan.Solution,e,Plan.system,one_demands _ _ _ _ _ _ _ l r]
  simp only [Center.Satisfies,List.forall_mem_append]
  simp [demands,needs,Use.generate,window,Ty.reduce,Ty.lower,Ty.read,booleans,
    primitive,Kind.upper,Center.Meaning,Named.eval,Center.Le]

end Fresh.Effect.Branch.Open
