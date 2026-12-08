import Goal.GraphCompositionChecksC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphSharedRuntimeC712

open Lexical MixedMono SharedMonoCoverage

/-- A declarative computed-let body and a model of the actual RHS
suffice to model the emitted joint packet. There is no success premise
on the surrounding inference or on its solver. -/
theorem shared_plain_has_model (env : Env) (rhs : Scheme) (body : Expr) (input out : MonoTy)
    (inhabited : rhs.Instance input)
    (typed : LocalTyping env.enums (SharedMono.scope env input) body out)
    (form : Plain env [false] body) :
    ∃ (p : Packet (count env rhs body)) (u : MonoTy),
      emit env (bank env body) [.mono (anchor env rhs body)] rhs.parameters body = some p ∧
      p.needs = [] ∧ (build env rhs body p).Instance u ∧ Subtype u out := by
  have room : FrameRoom (bank env body) ([.mono (anchor env rhs body)] : List (Frame (count env rhs body))) :=
    frameRoomMono (frames := []) (by intro s no; simp at no) _
  obtain ⟨p,built⟩ := emit_plain env (bank env body) (count env rhs body) (bankEnough env body) body
    [.mono (anchor env rhs body)] rhs.parameters (Nat.le_refl _) room form
  obtain ⟨a,compatible,bounds,rfl⟩ := inhabited
  let extra : Assignment (bodyWidth env body) := fun _ _ => .any
  let base := Apply.joinAssignment a extra
  let move := Apply.leftIndex (n := rhs.parameters) (bodyWidth env body)
  have baseOk : Intro.Compatible base := by
    intro i c k q seen
    by_cases low : i.val < rhs.parameters
    · simp [base,Apply.joinAssignment,low] at seen ⊢
      exact compatible _ c k q seen
    · simp [base,Apply.joinAssignment,low,extra] at seen ⊢
      cases k <;> cases q <;> exact seen
  have initial : (fun p i => base p (move i)) = a := Apply.join_left a extra
  have root : (anchor env rhs body).subst base = rhs.body.subst a := by
    change ((rhs.body.subst (fun _ i => .param (move i))).subst base) = _
    rw [Apply.subst_rename,initial]
  have fixedBefore (candidate : Assignment (count env rhs body)) (kept : Kept base candidate rhs.parameters) :
      (anchor env rhs body).subst candidate = (anchor env rhs body).subst base := by
    change ((rhs.body.subst (fun _ i => .param (move i))).subst candidate) =
      ((rhs.body.subst (fun _ i => .param (move i))).subst base)
    rw [Apply.subst_rename,Apply.subst_rename]
    congr 1
    funext p slot
    exact kept p (move slot) slot.isLt
  have stable : FrameStability [.mono (anchor env rhs body)] base rhs.parameters := by
    intro l r aL aR term present
    have same := Frame.mono.inj (List.mem_singleton.mp present)
    subst term
    exact (fixedBefore l aL).trans (fixedBefore r aR).symm
  have scope : Scope env base [] [.mono (anchor env rhs body)] (SharedMono.scope env (rhs.body.subst a)) := by
    rw [← root]
    exact .computed .base
  obtain ⟨assigned,receipt,below⟩ := covers (bank env body) (count env rhs body) (bankEnough env body)
    typed _ [] base rhs.parameters rhs.parameters p scope (Nat.le_refl _) baseOk stable built True.intro
  have void : p.needs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro need appears
    obtain ⟨_,impossible,_⟩ := receipt.needs need appears
    simp at impossible
  have preserved : (fun p i => assigned p (move i)) = a := by
    rw [← initial]
    funext p i
    exact receipt.kept p (move i) i.isLt
  refine ⟨p,p.body.subst assigned,built,void,⟨assigned,receipt.compatible,?_,rfl⟩,below⟩
  intro b used
  have sat : Apply.Holds assigned b := by
    rcases List.mem_append.mp used with earlier | later
    · obtain ⟨old,mem,rfl⟩ := List.mem_map.mp earlier
      apply (Apply.holds_mapBound move assigned old).mpr
      rw [preserved]
      cases old <;> exact bounds _ mem
    · exact receipt.bounds _ later
  cases b <;> exact sat

def PacketShape (env : Env) (rhs : Scheme) (body : Expr) : Prop :=
  ∀ p : Packet (count env rhs body),
    emit env (bank env body) [.mono (anchor env rhs body)] rhs.parameters body = some p →
    p.needs = [] → GraphNormalize.supported (build env rhs body p) = true

theorem complete_shared_scope (env : Env) (rhs : Scheme) (source prepared : Expr)
    (input out : MonoTy) (inhabited : rhs.Instance input)
    (scopePlan : ExtendedRewrite.Plan (AliasRoutes.arity env) source prepared)
    (typed : LocalTyping env.enums (SharedMono.scope env input) source out)
    (plain : Plain env [false] prepared) (shape : PacketShape env rhs prepared) :
    ∃ choice, AliasRoutes.shared env rhs source = some choice := by
  have live := AliasVariables.liveCons (AliasVariables.signaturesLive env.enums env.locals)
    (b := .mono input) ⟨input,BindingTyping.mono⟩
  have sized : ExtendedRewrite.Plan (SharedMono.scope env input).length source prepared :=
    by simpa [SharedMono.scope,SharedMono.scopeWith] using scopePlan
  have correct := (ExtendedRewrite.readback _ _ live sized out).mp typed
  obtain ⟨pack,u,built,closed,receipt,_⟩ :=
    shared_plain_has_model env rhs prepared input out inhabited correct plain
  have checked := GraphRuntimeC712.normalized_search_complete _ (shape pack built closed) ⟨u,receipt⟩
  have direct : run env rhs prepared = some (build env rhs prepared pack) := by
    simp [run,built,closed,checked]
  exact AliasRoutes.shared_succeeds_of_planned_mono env rhs source prepared _ scopePlan direct

theorem complete_computed_let (env : Env) (source body prepared : Expr) (rhs : Scheme)
    (computed : source.isValue = false) (found : Impl.infer env source = .ok rhs)
    (reads : ComputedLet.read rhs.body = none)
    (plan : ExtendedRewrite.Plan (AliasRoutes.arity env) body prepared)
    (plain : Plain env [false] prepared) (shape : PacketShape env rhs prepared)
    (out : MonoTy) (typed : Typing env (.letE source body) out) :
    ∃ actual, Impl.infer env (.letE source body) = .ok actual := by
  obtain ⟨sourceType,sourceTyping,bodyTyping⟩ := ComputedLet.exposeMono typed computed
  obtain ⟨u,actual,below⟩ := ApplyPrincipal.returned_is_principal env source rhs found _ sourceTyping
  obtain ⟨s,bodyFound⟩ := complete_shared_scope env rhs body prepared u out actual plan
    (SharedMonoCoverage.lower_scope env body u sourceType out below bodyTyping) plain shape
  exact ⟨s,by simp [Impl.infer_computed_let env source body computed,found,reads,Impl.finishShared,bodyFound]⟩

theorem complete_bound_case (env : Env) (source body prepared : Expr) (rhs : Scheme)
    (found : Impl.infer env source = .ok rhs) (reads : ComputedLet.read rhs.body = none)
    (plan : ExtendedRewrite.Plan (AliasRoutes.arity env) body prepared)
    (plain : Plain env [false] prepared) (shape : PacketShape env rhs prepared)
    (out : MonoTy) (typed : Typing env (.caseE source [(.bind,body)]) out) :
    ∃ actual, Impl.infer env (.caseE source [(.bind,body)]) = .ok actual := by
  obtain ⟨sourceType,sourceTyping,bodyTyping⟩ := SingleCase.bind_covers env source body out typed
  obtain ⟨u,actual,below⟩ := ApplyPrincipal.returned_is_principal env source rhs found _ sourceTyping
  obtain ⟨s,bodyFound⟩ := complete_shared_scope env rhs body prepared u out actual plan
    (SharedMonoCoverage.lower_scope env body u sourceType out below bodyTyping) plain shape
  exact ⟨s,by simp [Impl.infer_bind_case env source body,found,reads,Impl.finishShared,bodyFound]⟩

#print axioms shared_plain_has_model
#print axioms complete_computed_let
#print axioms complete_bound_case

end Yulang.Goal.GraphSharedRuntimeC712
