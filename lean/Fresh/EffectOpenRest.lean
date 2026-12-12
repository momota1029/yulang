import Fresh.EffectOpenId

namespace Fresh.Effect.Branch.Open
variable {n : Nat}

theorem visible_rest (d : Ty) (t θ p) :
    p ∈ (Ty.visible d (.miss (.tag t .bind) d)).read θ ↔
      p ∈ d.read θ ∧ tag p ≠ some t := by
  rw [Ty.read,Scope.visible_exact,← Ty.read_omitTag]
  constructor
  · rintro ⟨m,y,h,e⟩
    exact ⟨m,fun eq => ((Ty.omitted ..).mp h).2 (e.trans eq)⟩
  · rintro ⟨m,e⟩
    exact ⟨m,p,(Ty.omitted ..).mpr ⟨m,e⟩,rfl⟩

def fallback (t : String) : ValueArms n :=
  .cons (.tag t .bind) (.lit (.int 0)) none (.cons .bind (.var 0) none .nil)

def withRest (t : String) (d : Ty) : Plan n :=
  plan (.casesOf (.var 0) (fallback t)) {vars := [d]}

theorem accepts_rest (t d) :
    (withRest (n := n) t d).limits = [] := Limit.catchAll (.miss (.tag t .bind) d)

theorem returned_rest (t d θ p) :
    p ∈ (withRest (n := n) t d).out.vals.read θ ↔
      p = .int () ∨ (p ∈ d.read θ ∧ tag p ≠ some t) := by
  change p ∈ [Data.int ()] ++
    ((Pat.bind.bindings ((Ty.visible d (.miss (.tag t .bind) d)).read θ)) ++ []) ↔ _
  have same (xs : Domain) : Pat.bind.bindings xs = xs := by simp [Pat.bindings,Pat.pick]
  rw [same,List.append_nil,List.mem_append,List.mem_singleton,visible_rest]

def returnId (t : String) : ValueArms n := .cons (.tag t .bind) (.var 0) none .nil

theorem catch_payload (z : Zone n) (m t i j r) :
    let p := catchPlan z m .nil (returnId t) {} ⟨together t i j,r⟩
    p.limits = [] ∧ p.out.vals.reduce = .plus (.var i) (.var j) := by
  refine ⟨one_covered (n := n) t i j,?_⟩
  change Ty.union (one (n := n) t (.var 0) (together t i j)).out.vals.reduce (.fixed []) = _
  rw [one_payload]
  simp [Ty.union]

theorem catch_limit (z : Zone n) (m t i r θ) :
    let p := catchPlan z m .nil (returnId t) {} ⟨.var i,r⟩
    p.limits.all (Limit.accepts θ) = true ↔ ∀ x ∈ θ i, tag x = some t :=
  one_tag (n := n) t i θ

theorem one_input (t : String) (i) (a : Assignment n) :
    (one t (.var 0) (.var i)).close a ≠ none ↔ ∀ x ∈ a.vals i, tag x = some t := by
  rw [← one_tag (n := n)]
  let p : Plan n := one t (.var 0) (.var i)
  have ok : p.tests.all (Test.check a.vals) = p.limits.all (Limit.accepts a.vals) := by
    change (true && (decide (Ty.read a.vals (.miss (.tag t .bind) (.var i)) = []) && true)) =
      (Limit.infer (.miss (.tag t .bind) (.var i))).all (Limit.accepts a.vals)
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_true,Bool.true_and,Limit.infer_exact,decide_eq_true_eq]
  change p.close a ≠ none ↔ p.limits.all (Limit.accepts a.vals) = true
  rw [Plan.close,ok]
  cases p.limits.all (Limit.accepts a.vals) <;> simp only [ite_true,Bool.false_eq_true,ite_false,ne_eq,not_true_eq_false,reduceCtorEq,not_false_eq_true]

theorem accepts_every_rest (t d) (a : Assignment n) :
    (withRest t d).close a = some ((withRest t d).out.read a) := by
  have all : (withRest (n := n) t d).tests.all (Test.check a.vals) = true := by
    change (true && (true && (decide (Ty.read a.vals
      (.miss .bind (.miss (.tag t .bind) d)) = []) && true))) = true
    simp only [Bool.true_and,Bool.and_true,decide_eq_true_eq]
    rw [← Limit.infer_exact,Limit.catchAll]
    rfl
  simp [Plan.close,all]

theorem flag_limit (z : Zone n) (k i r) :
    (catchPlan z .glob (Flag.operations k) Flag.values {} ⟨.var i,r⟩).limits =
      [⟨.var i,[.tag "flag" (.bit true),.tag "flag" (.bit false)]⟩] := rfl

end Fresh.Effect.Branch.Open
