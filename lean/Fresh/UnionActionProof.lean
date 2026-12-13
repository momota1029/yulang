import Fresh.UnionLocalMethod

/-! What acceptance of a recursive group guarantees for each local
    computation, including in branches that are never evaluated. -/
namespace Fresh.Interval.UnionFlow
open Fresh.Effect.Branch.Method (Plan)
open Fresh.Effect.Branch.Method.Mixed (Chain)
open Tail (Selects Realizes wrap)
variable {n : Nat}

def ActionInput.Resolved (x : ActionInput n) (p : Plan n) :=
  match x with
  | .plain _ => True
  | .mixed w e => ∃ t ks s hs,
    e = List.foldl Tail.extend (.start t) ks ∧ t.Typing {} s ∧
    Selects w ks s hs ∧ p.expanded = wrap hs t ∧ Realizes hs t

private theorem spine (e : Chain n) :
    ∃ t ks, e = List.foldl Tail.extend (.start t) ks := by
  induction e with
  | start t => exact ⟨t,[],rfl⟩
  | dot e c ih =>
    obtain ⟨t,ks,rfl⟩ := ih
    exact ⟨t,ks ++ [.dot c],by rw [List.foldl_append]; rfl⟩
  | explicit e h ih =>
    obtain ⟨t,ks,rfl⟩ := ih
    exact ⟨t,ks ++ [.explicit h],by rw [List.foldl_append]; rfl⟩

theorem ActionInput.resolved {x : ActionInput n} {p} (h : x.Typing p)
    (closed : Action.Closed p.summary) : x.Resolved p := by
  cases x with
  | plain => trivial
  | mixed w e =>
    obtain ⟨t,ks,rfl⟩ := spine e
    obtain ⟨s,hs,ty,sel,eq,_⟩ := (Tail.local_plan w 0 t ks p).mp
      ⟨(ActionInput.exact ..).mpr h,closed⟩
    exact ⟨t,ks,s,hs,rfl,ty,sel,eq,(Tail.local_emits w 0 _ _ ty sel).2.2⟩

def Action.Evidence (a : Action) :=
  ∃ p, a.source.Typing p ∧ Action.Closed p.summary ∧ a.source.Resolved p ∧
    a.infer = some (Action.mask p.summary) ∧
    a.emit = some ⟨a.n,Fresh.Effect.Branch.Machine.emit p.expanded,a.fuel⟩ ∧
    a.eval.Safe (fun k => Action.mask p.summary k = true)

theorem Action.evidence (a : Action) : a.Evidence ↔ ∃ r, a.Admits r := by
  constructor
  · rintro ⟨p,ty,⟨pure,vals⟩,_⟩
    exact ⟨fun _ => True,p,ty,pure,fun v m => (vals v m).imp fun _ h => ⟨h,trivial⟩⟩
  · rintro ⟨r,ok⟩
    obtain ⟨p,ty,pure,vals⟩ := ok
    have closed : Action.Closed p.summary := ⟨pure,fun v m => (vals v m).imp fun _ h => h.1⟩
    have hit := (a.lowered_exact _).mpr ty
    have inferred : a.infer = some (Action.mask p.summary) := by
      simp [Action.infer,hit,(Action.boundary_exact ..).mpr closed]
    refine ⟨p,ty,closed,ActionInput.resolved ty closed,inferred,by simp [Action.emit,hit],?_⟩
    have ok : a.Admits (fun _ => True) :=
      ⟨p,ty,pure,fun v m => (closed.2 v m).imp fun _ h => ⟨h,trivial⟩⟩
    simpa only [Action.out,inferred,Option.getD_some,and_true] using Action.safe ok

def Expr.Effects : Expr → Prop
  | .lit .. | .read .. => True
  | .action _ a => a.Evidence
  | .call _ _ a | .index _ _ a | .ascribe _ _ a | .display _ a | .abort _ a
  | .cover _ _ a => a.Effects
  | .bind _ a b | .binary _ _ a b => a.Effects ∧ b.Effects
  | .branch _ c a b => c.Effects ∧ a.Effects ∧ b.Effects

theorem Typed.effects {use s ns e} (ok : Typed use s ns e) : e.Effects := by
  induction e generalizing ns with
  | lit | read => trivial
  | action _ a => exact a.evidence.mpr ⟨_,ok⟩
  | call _ _ _ ih | index _ _ _ ih | ascribe _ _ _ ih | display _ _ ih | abort _ _ ih
  | cover _ _ _ ih => exact ih ok.1
  | bind _ _ _ a b => exact ⟨a ok.1,b ok.2.2⟩
  | binary _ _ _ _ a b => exact ⟨a ok.1,b ok.2.1⟩
  | branch _ _ _ _ c a b => exact ⟨c ok.1,a ok.2.2.1,b ok.2.2.2.1⟩

theorem Module.effects {m : Module} {r} (ok : m.Solution r) :
    ∀ i ∈ m.names, (m.defs i).body.Effects := by
  intro i mem
  obtain ⟨_,typed⟩ := (ok i mem).1
  exact Typed.effects (typed i (m.deps.self mem))

end Fresh.Interval.UnionFlow
