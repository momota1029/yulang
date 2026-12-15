import Fresh.ScriptPrerequisites

/-! §6.3. Two premises may have a common associated result even when
    their selected implementations and rows differ. The equation checks
    completed evidence only. -/
namespace Fresh.Effect.ScriptRows.Prerequisites
open Fresh.Interval
open Where (Goal Registry Dictionary Rule)
open Named (Value)

def shared (j k l m : Nat) : Where.Output × Where.Output :=
  (.var (.child j k),.var (.child l m))

variable {r : Registry} {g : Goal} {i j k l m : Nat} {ys : Where.Bindings}
  {ds : List Dictionary} {a b : Dictionary} {σ : Named.Env}

theorem shared_exact (left : ds[j]? = some a) (right : ds[l]? = some b) :
    Rule.satisfied σ ds (shared j k l m) = true ↔
      ∃ t, a.answer k = some t ∧ b.answer m = some t := by
  simp only [Rule.satisfied,shared,Where.read,left,right,Option.bind_some]
  cases a.answer k <;> cases b.answer m <;> simp [eq_comm]

/-- A merge can redirect all obligations of the second representative
    to the first. This also preserves failure on absent projections. -/
theorem redirect (r : Rule) (σ : Named.Env) (ds : List Dictionary)
    (x y : Where.Output) (zs : List Where.Output) :
    ({r with equations := (x,y) :: (zs.map fun z => (y,z)) ++ r.equations}
      : Rule).produce σ ds =
    ({r with equations := (x,y) :: (zs.map fun z => (x,z)) ++ r.equations}
      : Rule).produce σ ds := by
  unfold Rule.produce
  simp only [List.cons_append, List.all_cons, List.all_append, List.all_map]
  by_cases h : Rule.satisfied σ ds (x,y) = true
  · have eq : Where.read σ ds x = Where.read σ ds y := by
      simp only [Rule.satisfied] at h
      split at h
      · rename_i a b p q
        simp [p,q,of_decide_eq_true h]
      · contradiction
    have same : Rule.satisfied σ ds ∘ (fun z => (y,z)) =
        Rule.satisfied σ ds ∘ (fun z => (x,z)) := by
      funext z
      simp only [Function.comp_apply, Rule.satisfied, eq]
    rw [same]
  · simp [h]

theorem same_answer (parent : r.Derives g (.node i ys ds))
    (eq : shared j k l m ∈ (r.rule i).equations)
    (left : ds[j]? = some a) (right : ds[l]? = some b) :
    ∃ t, a.answer k = some t ∧ b.answer m = some t := by
  cases parent with
  | @intro _ _ σ _ _ _ _ _ _ prod =>
    unfold Rule.produce at prod
    split at prod
    · rename_i all
      exact (shared_exact (σ := σ) left right).mp (List.all_eq_true.mp all _ eq)
    · contradiction

/-- The same answer is available to the parent while the two methods
    may carry completely independent operation lists. -/
theorem siblings (ok : r.Valid) (parent : r.Derives g (.node i ys ds))
    (eq : shared j k l m ∈ (r.rule i).equations)
    (left : ds[j]? = some a) (right : ds[l]? = some b)
    {v u h : Nat} {s : Slots} {xs zs : List Key}
    (out : (r.rule i).outputs.lookup v = some (.var (.child j k)))
    (slot : s i h = some (.child l u)) (row : Reads s b u zs)
    {f : Nat} (other : Reads s a f xs) :
    ∃ t p q, p.mass < g.mass ∧ q.mass < g.mass ∧
      query r s p k f = some (t,xs) ∧ query r s q m u = some (t,zs) ∧
      query r s g v h = some (t,zs) := by
  obtain ⟨t,first,last⟩ := same_answer parent eq left right
  obtain ⟨p,lp,pa⟩ := descend ok parent left
  obtain ⟨q,lq,qb⟩ := descend ok parent right
  refine ⟨t,p,q,lp,lq,query_exact.mpr ⟨ok,a,pa,first,other⟩,
    query_exact.mpr ⟨ok,b,qb,last,row⟩,
    query_exact.mpr ⟨ok,_,parent,?_,.child slot right row⟩⟩
  cases parent with
  | intro _ _ _ _ prod =>
    rw [Dictionary.answer,Impl.produce_exact prod,Impl.lookup_map,out]
    simp [Universal.subst,Impl.assignment,left,first]

/-- A repeated parameter contributes every occurrence to the lower
    bound. A scalar representation is available exactly when the join
    has a single maximal tag, independently of the field order. -/
def ColumnJoin (xs : List Base) (a : Base) : Prop :=
  ∀ k, (∃ t ∈ xs, Base.below k t) ↔ Base.below k a

theorem column_exact {xs : List Base} {a : Base} :
    ColumnJoin xs a ↔ a ∈ xs ∧ ∀ t ∈ xs, Base.below t a := by
  constructor
  · intro h
    have upper : ∀ t ∈ xs, Base.below t a :=
      fun t m => (h t).mp ⟨t,m,Base.refl _⟩
    obtain ⟨b,m,ab⟩ := (h a).mpr (Base.refl _)
    exact ⟨Base.antisymm ab (upper b m) ▸ m,upper⟩
  · rintro ⟨m,h⟩ k
    exact ⟨fun ⟨t,n,le⟩ => Base.trans le (h t n), fun le => ⟨a,m,le⟩⟩

theorem column_independent {xs ys : List Base} {a b : Base}
    (members : ∀ t, t ∈ xs ↔ t ∈ ys)
    (x : ColumnJoin xs a) (y : ColumnJoin ys b) : a = b := by
  obtain ⟨ma,ha⟩ := column_exact.mp x
  obtain ⟨mb,hb⟩ := column_exact.mp y
  exact Base.antisymm (hb a ((members a).mp ma)) (ha b ((members b).mpr mb))

end Fresh.Effect.ScriptRows.Prerequisites
