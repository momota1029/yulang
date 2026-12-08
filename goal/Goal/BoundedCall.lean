import Goal.Apply
import Goal.FunctionOrder

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.BoundedCall

abbrev Assignment (n : Nat) := (p : Polarity) → Fin n → Ty Empty p

abbrev left (fn arg : Scheme) (i : Fin fn.parameters) :
    Fin ((fn.parameters + arg.parameters) + 2) :=
  Apply.leftIndex 2 (Apply.leftIndex arg.parameters i)

abbrev right (fn arg : Scheme) (i : Fin arg.parameters) :
    Fin ((fn.parameters + arg.parameters) + 2) :=
  Apply.leftIndex 2 (Apply.rightIndex fn.parameters i)

abbrev parameter (fn arg : Scheme) (i : Fin 2) :
    Fin ((fn.parameters + arg.parameters) + 2) :=
  Apply.rightIndex (fn.parameters + arg.parameters) i

/-- A call needs a callable instance, not a syntactic arrow in its already
compiled head. The inherited source schemes and the two fresh call views
remain freely instantiable, subject to the two frozen relations. -/
abbrev packet (fn arg : Scheme) : Scheme :=
  ⟨(fn.parameters + arg.parameters) + 2,
    .subtype (fn.body.subst (fun _ i => .param (left fn arg i)))
      (.arrow (.param (parameter fn arg 0)) (.param (parameter fn arg 1))) ::
    .accepts (arg.body.subst (fun _ i => .param (right fn arg i))) (.param (parameter fn arg 0)) ::
      fn.bounds.map (Apply.mapBound (left fn arg)) ++ arg.bounds.map (Apply.mapBound (right fn arg)),
    .param (parameter fn arg 1)⟩

private theorem instantiates {n : Nat} (s : Scheme) (a : Assignment n) (inject : Fin s.parameters → Fin n)
    (coherent : Intro.Compatible a) (all : ∀ b ∈ s.bounds, Apply.Holds a (Apply.mapBound inject b)) :
    s.Instance (s.body.subst (fun p i => a p (inject i))) := by
  refine ⟨(fun p i => a p (inject i)),fun i => coherent (inject i),?_,rfl⟩
  intro b used
  have hb := (Apply.holds_mapBound inject a b).mp (all b used)
  cases b <;> exact hb

theorem unpack (fn arg : Scheme) (out : MonoTy) (instanceOut : (packet fn arg).Instance out) :
    ∃ (d : Demand) (head actual : MonoTy),
      fn.Instance head ∧ arg.Instance actual ∧ Subtype head (.arrow d out) ∧ Accepts CastTable.empty actual d := by
  obtain ⟨a,coherent,all,rfl⟩ := instanceOut
  let fl : Assignment fn.parameters := fun p i => a p (left fn arg i)
  let ar : Assignment arg.parameters := fun p i => a p (right fn arg i)
  let d := a .demand (parameter fn arg 0)
  have each : ∀ b ∈ (packet fn arg).bounds, Apply.Holds a b := fun b hb => by cases b <;> exact all _ hb
  refine ⟨d,fn.body.subst fl,arg.body.subst ar,instantiates fn a _ coherent ?_,
    instantiates arg a _ coherent ?_,?_,?_⟩
  · intro b hb
    exact each _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map_of_mem hb))))
  · intro b hb
    exact each _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map_of_mem hb))))
  · have seen : Subtype ((fn.body.subst (fun _ i => .param (left fn arg i))).subst a)
        (.arrow d (a .producer (parameter fn arg 1))) := each _ List.mem_cons_self
    rw [Apply.subst_rename] at seen
    exact seen
  · have seen : Accepts CastTable.empty ((arg.body.subst (fun _ i => .param (right fn arg i))).subst a) d :=
      each _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [Apply.subst_rename] at seen
    exact seen

private def fresh (d : Demand) (out : MonoTy) : Assignment 2 := fun p i =>
  if i = 0 then
    match p with | .demand => d | .producer => .any
  else
    match p with | .demand => .never | .producer => out

private theorem fresh_ok (d : Demand) (out : MonoTy) : Intro.Compatible (fresh d out) := by
  intro i casts depth q h
  by_cases hx : i = 0
  · simp [fresh,hx] at h ⊢
    cases depth <;> cases q <;> simp_all [Probe.holdsAt,Probe.step]
  · simp [fresh,hx]
    exact FunctionOrder.neverProbe casts depth q

private theorem join_ok {n m : Nat} (a : Assignment n) (b : Assignment m)
    (l : Intro.Compatible a) (r : Intro.Compatible b) : Intro.Compatible (Apply.joinAssignment a b) := by
  intro i casts k q h
  by_cases low : i.val < n
  · simp [Apply.joinAssignment,low] at h ⊢
    exact l _ casts k q h
  · simp [Apply.joinAssignment,low] at h ⊢
    exact r _ casts k q h

theorem pack (fn arg : Scheme) (head actual : MonoTy) (d : Demand) (out : MonoTy)
    (lhs : fn.Instance head) (rhs : arg.Instance actual)
    (callable : Subtype head (.arrow d out)) (callFits : Accepts CastTable.empty actual d) :
    (packet fn arg).Instance out := by
  obtain ⟨a,aOk,aBound,rfl⟩ := lhs
  obtain ⟨b,bOk,bBound,rfl⟩ := rhs
  let front := Apply.joinAssignment a b
  let joined := Apply.joinAssignment front (fresh d out)
  have old : (fun p i => joined p (Apply.leftIndex 2 i)) = front :=
    Apply.join_left front (fresh d out)
  have rhs : (fun p i => joined p (right fn arg i)) = b := by
    funext p i
    change joined p (Apply.leftIndex 2 (Apply.rightIndex fn.parameters i)) = b p i
    exact (congrFun (congrFun old p) _).trans (congrFun (congrFun (Apply.join_right a b) p) i)
  have lhs : (fun p i => joined p (left fn arg i)) = a := by
    funext p i
    change joined p (Apply.leftIndex 2 (Apply.leftIndex arg.parameters i)) = a p i
    exact (congrFun (congrFun old p) _).trans (congrFun (congrFun (Apply.join_left a b) p) i)
  have newer : (fun p i => joined p (parameter fn arg i)) = fresh d out :=
    Apply.join_right front (fresh d out)
  have input : joined .demand (parameter fn arg 0) = d := congrFun (congrFun newer _) _
  have output : joined .producer (parameter fn arg 1) = out := congrFun (congrFun newer _) _
  refine ⟨joined,join_ok _ _ (join_ok _ _ aOk bOk) (fresh_ok _ _),?_,output⟩
  intro bound used
  have body : Apply.Holds joined bound := by
    rcases List.mem_cons.mp used with special | rest
    · subst bound
      change Subtype ((fn.body.subst (fun _ i => .param (left fn arg i))).subst joined)
        (.arrow (joined .demand (parameter fn arg 0)) (joined .producer (parameter fn arg 1)))
      rw [Apply.subst_rename,lhs,input,output]
      exact callable
    · rcases List.mem_cons.mp rest with fitting | inherited
      · subst bound
        change Accepts CastTable.empty ((arg.body.subst (fun _ i => .param (right fn arg i))).subst joined)
          (joined .demand (parameter fn arg 0))
        rw [Apply.subst_rename,rhs,input]
        exact callFits
      · rcases List.mem_append.mp inherited with fl | ar
        · obtain ⟨orig,mem,rfl⟩ := List.mem_map.mp fl
          apply (Apply.holds_mapBound (left fn arg) joined orig).mpr
          rw [lhs]
          cases orig <;> exact aBound _ mem
        · obtain ⟨orig,mem,rfl⟩ := List.mem_map.mp ar
          apply (Apply.holds_mapBound (right fn arg) joined orig).mpr
          rw [rhs]
          cases orig <;> exact bBound _ mem
  cases bound <;> exact body

theorem sound (env : Env) (ef ea : Expr) (fn arg : Scheme) (t : MonoTy)
    (fSound : ∀ v, fn.Instance v → Typing env ef v)
    (aSound : ∀ v, arg.Instance v → Typing env ea v)
    (valid : (packet fn arg).Instance t) : Typing env (.app ef ea) t := by
  obtain ⟨_,_,_,f,a,fnType,argType⟩ := unpack fn arg t valid
  exact LocalTyping.app (LocalTyping.subsume (fSound _ f) fnType) (LocalTyping.check (aSound _ a) argType)

end Yulang.Goal.BoundedCall

