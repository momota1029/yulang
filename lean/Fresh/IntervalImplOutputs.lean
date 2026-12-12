import Fresh.IntervalImplSignature

/-! A resolved output specializes the same type expression used in
    declaration checking. Every declared key has a value. -/
namespace Fresh.Interval.Impl
open Named (Value eval)
open Where (Rule Dictionary Source)
open Universal (subst)

def assignment (σ : Named.Env) (ds : List Dictionary) : Source → Value
  | .input i => σ i
  | .child j k => (ds[j]?.bind (Dictionary.answer k)).getD .any

theorem read_exact {σ ds a u} (h : Where.read σ ds a = some u) :
    subst (assignment σ ds) a = u := by
  induction a generalizing u with
  | var i =>
    cases i with
    | input => exact Option.some.inj h
    | child =>
      rw [Where.read] at h
      simp only [subst,assignment,h,Option.getD_some]
  | app f a ih =>
    obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [subst,ih e]
  | arr a b ha hb =>
    obtain ⟨x,hx,k⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp k
    rw [subst,ha hx,hb hy]
  | _ => exact Option.some.inj h

theorem equations_exact {r : Rule} {σ ds ys} (h : r.produce σ ds = some ys) :
    Unify.Solution r.equations (assignment σ ds) := by
  unfold Where.Rule.produce at h
  split at h
  · rename_i all
    intro e mem
    have ok := List.all_eq_true.mp all e mem
    unfold Rule.satisfied at ok
    cases l : Where.read σ ds e.1 <;> cases b : Where.read σ ds e.2 <;>
      simp only [l,b,decide_eq_true_eq,Bool.false_eq_true] at ok
    all_goals try contradiction
    rw [read_exact l,read_exact b,ok]
  · contradiction

theorem produce_exact {r : Rule} {σ ds ys} (h : r.produce σ ds = some ys) :
    ys = r.outputs.map (fun x => (x.1,subst (assignment σ ds) x.2)) := by
  unfold Where.Rule.produce at h
  split at h
  · generalize r.outputs = xs at h ⊢
    induction xs generalizing ys with
    | nil =>
      simp only [List.mapM_nil,Option.pure_def,Option.some.injEq] at h
      exact h.symm
    | cons x xs ih =>
      rw [List.mapM_cons] at h
      obtain ⟨v,get,next⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u,e,rfl⟩ := Option.map_eq_some_iff.mp get
      obtain ⟨tail,m,done⟩ := Option.bind_eq_some_iff.mp next
      cases Option.some.inj done
      rw [List.map_cons,read_exact e,ih m]
  · contradiction

theorem lookup_map {α : Type} (f : α → Value) (xs : List (Nat × α)) (k) :
    Where.lookup k (xs.map fun x => (x.1,f x.2)) = (xs.lookup k).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    by_cases e : i = k
    · subst i; rw [List.map_cons,Where.lookup,ite_eq_left rfl,List.lookup,show (k == k) = true from Nat.beq_refl k]; rfl
    · rw [List.map_cons,Where.lookup,ite_eq_right e,List.lookup,
        show (k == i) = false from Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true (Ne.symm e)),ih]

theorem outputs_total {s : Signatures} {r : Rule} {bs σ ds ys}
    (valid : Layout s r bs) (h : r.produce σ ds = some ys) :
    ∀ k ∈ (s r.head.role).keys, ∃ u, Where.lookup k ys = some u := by
  intro k m
  have mem := valid.required k m
  rw [produce_exact h,lookup_map]
  obtain ⟨⟨i,t⟩,hin,eq⟩ := List.mem_map.mp mem
  cases a : r.outputs.lookup k with
  | some u => exact ⟨_,rfl⟩
  | none =>
    have no := List.lookup_eq_none_iff.mp a _ hin
    simp [← eq] at no

theorem lift_exact (σ ds t) : subst (assignment σ ds) (lift t) = eval σ t := by
  rw [lift,Universal.compose,← Universal.subst_eval]
  rfl

theorem head_exact {r : Rule} {σ ds ys} (h : r.produce σ ds = some ys) (i) :
    subst (assignment σ ds) ∘ head r = actual (r.head.apply σ) (.node i ys ds) := by
  funext p
  cases p with
  | input j =>
    simp only [Function.comp_apply,head,ports,actual,Where.Pattern.apply,List.getElem?_map]
    cases r.head.args[j]? <;> simp [subst,lift_exact]
  | assoc k =>
    simp only [Function.comp_apply,head,ports,actual,Dictionary.answer,produce_exact h,lookup_map]
    cases r.outputs.lookup k <;> rfl

end Fresh.Interval.Impl
