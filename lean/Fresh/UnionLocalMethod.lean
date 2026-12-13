import Fresh.UnionTailEffects

/-! The same sequence of unresolved methods can occur inside an expression
    or at a producer's caller. For a single computation the two selection
    rules agree, including rejection, emission and shallow resumption. -/
namespace Fresh.Interval.UnionFlow.Tail
open Fresh.Effect.Branch (Term Summary)
open Fresh.Effect.Branch.Method (Step Plan)
open Fresh.Effect.Branch.Method.Mixed (Chain Pick pick_exact)
variable {n : Nat}

def extend (x : Chain n) : Step n → Chain n
  | .dot c => x.dot c
  | .explicit h => x.explicit h

def action (fuel : Nat) (w : Roles n) (t : Term n) (ks : List (Step n)) :=
  Action.mixed fuel w (ks.foldl extend (.start t))

variable (w : Roles n)

private def Plans (x : Chain n) (p : Plan n) :=
  x.Typing (w.catalog.indexed w.needs) p

private theorem plans_step (x : Chain n) (k p) :
    Plans w (extend x k) p ↔ ∃ q h, Plans w x q ∧ Matches w q.summary k h ∧
      h.Typing w.catalog q.summary p.summary ∧ p.expanded = h.wrap q.expanded := by
  cases k with
  | explicit f =>
    simp only [extend,Plans,Chain.Typing,Matches]
    constructor
    · rintro ⟨q,pre,ty,eq⟩
      exact ⟨q,.act f,pre,rfl,ty,eq⟩
    · rintro ⟨q,_,pre,rfl,ty,eq⟩
      exact ⟨q,pre,ty,eq⟩
  | dot c =>
    simp only [extend,Plans,Chain.Typing,← pick_exact,← choose_exact,choose]
    apply exists_congr
    intro q
    apply exists_congr
    intro h
    cases h <;> rfl

private theorem plans_chain (ks : List (Step n)) (x p) :
    Plans w (ks.foldl extend x) p ∧ Action.Closed p.summary ↔
    ∃ q hs, Plans w x q ∧ Selects w ks q.summary hs ∧
      p.expanded = wrap hs q.expanded ∧ p.expanded.Typing {} p.summary := by
  induction ks generalizing x with
  | nil =>
    constructor
    · rintro ⟨pre,ok⟩
      exact ⟨p,[],pre,⟨ok,rfl⟩,rfl,Chain.expansion pre⟩
    · rintro ⟨q,hs,pre,⟨ok,rfl⟩,eq,ty⟩
      change p.expanded = q.expanded at eq
      have unique := Chain.expansion pre
      rw [eq] at ty
      have same := q.expanded.compile.unique ty unique
      have : p = q := by cases p; cases q; congr
      subst q
      exact ⟨pre,ok⟩
  | cons k ks ih =>
    rw [List.foldl_cons,ih]
    constructor
    · rintro ⟨q,hs,pre,sel,eq,ty⟩
      obtain ⟨u,h,start,hit,step,same⟩ := (plans_step ..).mp pre
      rw [same] at eq
      exact ⟨u,h::hs,start,⟨h,_,hs,hit,step,sel,rfl⟩,eq,ty⟩
    · rintro ⟨u,_,start,⟨h,s,hs,hit,step,sel,rfl⟩,eq,ty⟩
      exact ⟨⟨h.wrap u.expanded,s⟩,hs,(plans_step ..).mpr ⟨u,h,start,hit,step,rfl⟩,sel,eq,ty⟩

theorem local_plan (fuel t ks) (p : Plan n) :
    (action fuel w t ks).lowered = some p ∧ Action.Closed p.summary ↔
      ∃ s hs, t.Typing {} s ∧ Selects w ks s hs ∧
        p.expanded = wrap hs t ∧ p.expanded.Typing {} p.summary := by
  change Chain.lower (w.catalog.indexed w.needs) (ks.foldl extend (.start t)) = some p ∧ _ ↔ _
  rw [Chain.exact]
  change Plans w _ _ ∧ _ ↔ _
  rw [plans_chain]
  constructor
  · rintro ⟨q,hs,⟨eq,ty⟩,sel,same,res⟩
    rw [eq] at same
    exact ⟨_,_,ty,sel,same,res⟩
  · rintro ⟨s,hs,ty,sel,same,res⟩
    exact ⟨⟨t,s⟩,hs,⟨rfl,ty⟩,sel,same,res⟩


/-- The admissible result types of the local expression are determined
    by the same unresolved choices and the same marked receiver. -/
theorem local_iff (fuel t ks r) : (action fuel w t ks).Admits r ↔
    ∃ s hs u, t.Typing {} s ∧ Selects w ks s hs ∧ (wrap hs t).Typing {} u ∧
      ∀ a ∈ u.vals, ∃ k, Action.kind a = some k ∧ r k := by
  constructor
  · rintro ⟨p,ty,pure,values⟩
    have closed : Action.Closed p.summary :=
      ⟨pure,fun x m => (values x m).imp fun _ h => h.1⟩
    obtain ⟨s,hs,input,sel,eq,out⟩ := (local_plan w fuel t ks p).mp
      ⟨(Action.lowered_exact ..).mpr ty,closed⟩
    rw [eq] at out
    exact ⟨s,hs,p.summary,input,sel,out,values⟩
  · rintro ⟨s,hs,u,input,sel,ty,values⟩
    let p : Plan n := ⟨wrap hs t,u⟩
    obtain ⟨hit,closed⟩ := (local_plan w fuel t ks p).mpr ⟨s,hs,input,sel,rfl,ty⟩
    exact ⟨p,(Action.lowered_exact ..).mp hit,closed.1,values⟩

theorem local_closed (fuel t ks) :
    (action fuel w t ks).infer.isSome = true ↔
      ∃ s hs, t.Typing {} s ∧ Selects w ks s hs := by
  have yes : (action fuel w t ks).infer.isSome = true ↔
      (action fuel w t ks).Admits (fun _ => True) := by
    simp [Action.exact,Option.isSome_iff_exists]
  rw [yes,local_iff]
  constructor
  · rintro ⟨_,_,_,input,sel,_⟩
    exact ⟨_,_,input,sel⟩
  · rintro ⟨s,hs,input,sel⟩
    obtain ⟨u,ty,_,values⟩ := expansion w sel input
    exact ⟨s,hs,u,input,sel,ty,fun x m => (values x m).imp fun _ h => ⟨h,trivial⟩⟩

theorem local_emits (fuel t ks) {s hs} (input : Term.Typing t {} s)
    (sel : Selects w ks s hs) :
    let a := action fuel w t ks
    a.emit = some ⟨n,Fresh.Effect.Branch.Machine.emit (wrap hs t),fuel⟩ ∧
      a.eval = force fuel hs (.suspended t) ∧ Realizes hs t := by
  obtain ⟨u,ty,_⟩ := expansion w sel input
  let p : Plan n := ⟨wrap hs t,u⟩
  have hit := ((local_plan w fuel t ks p).mpr ⟨s,hs,input,sel,rfl,ty⟩).1
  have code : (action fuel w t ks).emit =
      some ⟨n,Fresh.Effect.Branch.Machine.emit (wrap hs t),fuel⟩ := by
    unfold Action.emit
    rw [hit]
    rfl
  refine ⟨code,?_,realizes sel (t.safety input (by simp [Fresh.Effect.Branch.Valid]))⟩
  simp only [Action.eval,code,force,Option.map_some,Option.getD_some]

end Fresh.Interval.UnionFlow.Tail
