import Fresh.IntervalImplOutputs

/-! Method signatures supplied by where dictionaries specialize together
    with the implementation's own signatures. Their order is the order of
    premises and, within each dictionary, the role declaration order. -/
namespace Fresh.Interval.Impl
open Named (Value)
open Where (Rule Pattern Dictionary)
open Universal (subst)

theorem methods_exact {α : Type} (r : Role) (f : Port → Named.Tree α) (σ : α → Value) :
    (methods r f).map (subst σ) = methods r (subst σ ∘ f) := by
  simp only [methods,List.map_map,Function.comp_def,Universal.compose]

theorem premise_exact {ds : List Dictionary} {j d} (hit : ds[j]? = some d) (σ p) :
    subst (assignment σ ds) ∘ premise p j = actual (p.apply σ) d := by
  funext k
  cases k with
  | input i =>
    simp only [Function.comp_apply,premise,ports,actual,Pattern.apply,List.getElem?_map]
    cases p.args[i]? <;> simp [subst,lift_exact]
  | assoc k =>
    simp only [Function.comp_apply,premise,ports,actual,subst,assignment,hit,Option.bind_some]

theorem premises_exact (s : Signatures) (σ : Named.Env) (ds : List Dictionary)
    (ps : List Pattern) (rest : List Dictionary) (offset : Nat)
    (len : ps.length = rest.length) (atIndex : ∀ j, ds[offset+j]? = rest[j]?) :
    ((ps.zipIdx offset).flatMap (fun x => methods (s x.1.role) (premise x.1 x.2))).map
        (subst (assignment σ ds)) =
      ((ps.map (fun p => p.apply σ)).zip rest).flatMap (fun x =>
        methods (s x.1.role) (actual x.1 x.2)) := by
  induction ps generalizing rest offset with
  | nil => rfl
  | cons p ps ih =>
    cases rest with
    | nil => exact False.elim (Nat.succ_ne_zero _ len)
    | cons d more =>
      have h : ds[offset]? = some d := atIndex 0
      have shift (j) : ds[offset + 1 + j]? = more[j]? := by
        rw [show offset+1+j = offset+(j+1) from by omega,atIndex,List.getElem?_cons_succ]
      simp only [List.zipIdx_cons,List.flatMap_cons,List.map_append,List.map_cons,
        List.zip_cons_cons,methods_exact,premise_exact h,ih more _ (Nat.succ.inj len) shift]
      rfl

theorem context_exact {r : Rule} {σ ds ys} (h : r.produce σ ds = some ys)
    (len : (r.children σ).length = ds.length) (s i) :
    ((assumptions s r).map (subst (assignment σ ds))).map LetPoly.mono =
      context s (r.head.apply σ) (.node i ys ds) (r.children σ) ds := by
  have eq : r.needs.length = ds.length := by simpa only [Rule.children,List.length_map] using len
  rw [assumptions,List.map_append,methods_exact,head_exact h i,
    premises_exact s σ ds r.needs ds 0 eq (by simp)]
  rfl

theorem specialize {v s r bs} (ok : Generic v s r bs) {σ ds ys}
    (h : r.produce σ ds = some ys) (len : (r.children σ).length = ds.length) (i) :
    Implements v (context s (r.head.apply σ) (.node i ys ds) (r.children σ) ds)
      (s r.head.role) bs (actual (r.head.apply σ) (.node i ys ds)) := by
  have generic := ok.implements (equations_exact h)
  rw [head_exact h i,context_exact h len s i] at generic
  exact generic

end Fresh.Interval.Impl
