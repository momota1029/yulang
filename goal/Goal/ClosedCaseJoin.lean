import Goal.ClosedCase

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ClosedCase

abbrev initial : Scheme := ⟨0,[],.never⟩

theorem initial_instance : initial.Instance .never :=
  ⟨fun _ i => i.elim0,fun i => i.elim0,
    (fun b used => False.elim ((List.not_mem_nil : b ∉ []) used)),rfl⟩

/-- Branch bounds are kept even if multiple patterns overlap. The frozen
ArmsTyping judgement checks every authored arm. Their producer union is a
join, and child numeric slots are freshened into disjoint intervals. -/
abbrev join (a b : Scheme) : Scheme :=
  let left := Apply.leftIndex (n := a.parameters) b.parameters
  let right := Apply.rightIndex (m := b.parameters) a.parameters
  ⟨a.parameters+b.parameters,a.bounds.map (Apply.mapBound left) ++ b.bounds.map (Apply.mapBound right),
    .union (a.body.subst (fun _ i => .param (left i))) (b.body.subst (fun _ i => .param (right i)))⟩

theorem pack (a b : Scheme) (u v : MonoTy) (left : a.Instance u) (right : b.Instance v) :
    (join a b).Instance (.union u v) := by
  obtain ⟨l,lc,lb,rfl⟩ := left
  obtain ⟨r,rc,rb,rfl⟩ := right
  let mix := Apply.joinAssignment l r
  have le := Apply.join_left l r
  have re := Apply.join_right l r
  refine ⟨mix,?_,?_,?_⟩
  · intro i casts k q h
    by_cases which : i.val<a.parameters
    · simp [mix,Apply.joinAssignment,which] at h ⊢
      exact lc _ casts k q h
    · simp [mix,Apply.joinAssignment,which] at h ⊢
      exact rc _ casts k q h
  · intro bound has
    have okay : Apply.Holds mix bound := by
      rcases List.mem_append.mp has with first | last
      · obtain ⟨origin,original,rfl⟩ := List.mem_map.mp first
        apply (Apply.holds_mapBound (Apply.leftIndex b.parameters) mix origin).mpr
        rw [le]
        cases origin <;> exact lb _ original
      · obtain ⟨origin,original,rfl⟩ := List.mem_map.mp last
        apply (Apply.holds_mapBound (Apply.rightIndex a.parameters) mix origin).mpr
        rw [re]
        cases origin <;> exact rb _ original
    cases bound <;> exact okay
  · change Ty.union ((a.body.subst (fun _ i => .param (Apply.leftIndex b.parameters i))).subst mix)
        ((b.body.subst (fun _ i => .param (Apply.rightIndex a.parameters i))).subst mix) =
      .union (a.body.subst l) (b.body.subst r)
    rw [Apply.subst_rename,Apply.subst_rename,le,re]

theorem unpack (a b : Scheme) (t : MonoTy) (joined : (join a b).Instance t) :
    ∃ u v, a.Instance u ∧ b.Instance v ∧ t = .union u v := by
  obtain ⟨m,compat,holds,rfl⟩ := joined
  let li := Apply.leftIndex (n := a.parameters) b.parameters
  let ri := Apply.rightIndex (m := b.parameters) a.parameters
  let l : (p : Polarity) → Fin a.parameters → Ty Empty p := fun p i => m p (li i)
  let r : (p : Polarity) → Fin b.parameters → Ty Empty p := fun p i => m p (ri i)
  have actual : ∀ c ∈ (join a b).bounds, Apply.Holds m c :=
    fun c h => by cases c <;> exact holds _ h
  refine ⟨a.body.subst l,b.body.subst r,⟨l,fun i => compat (li i),?_,rfl⟩,
    ⟨r,fun i => compat (ri i),?_,rfl⟩,?_⟩
  · intro c mem
    have h := (Apply.holds_mapBound li m c).mp
      (actual _ (List.mem_append_left _ (List.mem_map_of_mem mem)))
    cases c <;> exact h
  · intro c mem
    have h := (Apply.holds_mapBound ri m c).mp
      (actual _ (List.mem_append_right _ (List.mem_map_of_mem mem)))
    cases c <;> exact h
  · change Ty.union ((a.body.subst (fun _ i => .param (li i))).subst m)
        ((b.body.subst (fun _ i => .param (ri i))).subst m) = .union (a.body.subst l) (b.body.subst r)
    rw [Apply.subst_rename,Apply.subst_rename]

private theorem arm_trans {enums : List EnumDecl} {ctx : List Binding} {input out target : MonoTy}
    {arms : List (Pattern × Expr)} (typed : ArmsTyping enums ctx input arms out)
    (low : Subtype out target) : ArmsTyping enums ctx input arms target := by
  induction arms with
  | nil => exact ArmsTyping.nil
  | cons first rest ih =>
    cases typed with
    | cons h head tail => exact ArmsTyping.cons h (LocalTyping.subsume head low) (ih tail)

abbrev GoodArms (env : Env) (family : Nat) (arms : List (Pattern × Expr)) (s : Scheme) : Prop :=
  (∃ t, s.Instance t) ∧ ∀ t, s.Instance t →
    ArmsTyping env.enums (env.locals.map Binding.signature) (.nominal family) arms t

abbrev CoveredArms (env : Env) (family : Nat) (arms : List (Pattern × Expr)) (s : Scheme) : Prop :=
  ∀ t, ArmsTyping env.enums (env.locals.map Binding.signature) (.nominal family) arms t →
    ∃ u, s.Instance u ∧ Subtype u t

theorem empty_sound (env : Env) (family : Nat) : GoodArms env family [] initial :=
  ⟨⟨.never,initial_instance⟩,fun _ _ => ArmsTyping.nil⟩

theorem empty_covers (env : Env) (family : Nat) : CoveredArms env family [] initial :=
  fun t _ => ⟨.never,initial_instance,Order.never_is_bottom t⟩

theorem join_sound (env : Env) (family : Nat) (pat : Pattern) (e : Expr) (codes : TypeRow)
    (selected : plan env family pat = some codes) (tail : List (Pattern × Expr)) (a b : Scheme)
    (head : (∃ t, a.Instance t) ∧ ∀ t, a.Instance t → Typing (extend env codes) e t)
    (rest : GoodArms env family tail b) :
    GoodArms env family ((pat,e)::tail) (join a b) := by
  constructor
  · obtain ⟨u,x⟩ := head.1
    obtain ⟨v,y⟩ := rest.1
    exact ⟨.union u v,pack a b u v x y⟩
  · intro out result
    obtain ⟨u,v,h,t,rfl⟩ := unpack a b out result
    have upA : Subtype u (.union u v) :=
      fun c need test => ((Order.accepts_union_iff _ _ _ _).mp test).1
    have upB : Subtype v (.union u v) :=
      fun c need test => ((Order.accepts_union_iff _ _ _ _).mp test).2
    exact consArm (plan_matches env family pat codes selected)
      (LocalTyping.subsume (head.2 u h) upA) (arm_trans (rest.2 v t) upB)

theorem join_covers (env : Env) (family : Nat) (pat : Pattern) (e : Expr) (codes : TypeRow)
    (selected : plan env family pat = some codes) (tail : List (Pattern × Expr)) (a b : Scheme)
    (head : ∀ t, Typing (extend env codes) e t → ∃ u, a.Instance u ∧ Subtype u t)
    (rest : CoveredArms env family tail b) :
    CoveredArms env family ((pat,e)::tail) (join a b) := by
  intro target actual
  have eTyping := covered_arm actual pat e List.mem_cons_self codes selected
  have tailTyping : ArmsTyping env.enums (env.locals.map Binding.signature) (.nominal family) tail target := by
    cases actual with
    | cons matched body remaining => exact remaining
  obtain ⟨u,i,lu⟩ := head _ eTyping
  obtain ⟨v,j,lv⟩ := rest _ tailTyping
  exact ⟨.union u v,pack a b u v i j,(Order.union_is_join _ _ _).mpr ⟨lu,lv⟩⟩

end Yulang.Goal.ClosedCase

