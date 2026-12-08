import Yulang.I144ShadowPolicyCompileC695

namespace Yulang.I144.C695.ShadowPolicy
open C693.GenericFamily
open C694.FiniteCover (sampleHandler)
open Shadow (pendingHandler)
open C690.Fragment (Binder expr variables)
open CommonEffectRequestGeneration (Computation Permission)
open Yulang.I141.C675 (Resolved)
variable {table : List (Decl n)} {Γ : Decoder n s E}

theorem chooseWith_covered (policy : ArmPolicy table s) (c : Resolved s) (perm : Permission) (op : Nat)
    (aP : Packet table E Γ a) (bP : Packet table (Computation × E) (monoΓ Γ) b)
    (cP : Packet table (Computation × (Computation × E)) (monoΓ (monoΓ Γ)) c.embed)
    (r : Decl n) (h : table[op]? = some r)
    (guard : r.locals = 0 ∨ (policy r c).isSome = true) :
    ∃ p, chooseWith policy c perm op aP bP cP (some r) h = some p := by
  cases found : policy r c with
  | some cert =>
    by_cases yes : perm.allows r.key = true
    · cases cert with
      | inl finite => exact ⟨sampleHandler perm op r h finite yes aP bP cP,by simp [chooseWith,found,yes]⟩
      | inr pending => exact ⟨pendingHandler perm op r h pending yes aP bP,by simp [chooseWith,found,yes]⟩
    · exact ⟨dead Γ _ (denied_no_typing (Γ := Γ) perm op r h (Bool.eq_false_iff.mpr yes)),
        by simp [chooseWith,found,yes]⟩
  | none =>
    have zero : r.locals = 0 := guard.resolve_right (by simp [found])
    obtain ⟨p,built⟩ := chooseHandler_covered perm op aP bP cP r h zero
    exact ⟨p,by simpa [chooseWith,found] using built⟩

set_option maxHeartbeats 700000 in
theorem coversWith (policy : ArmPolicy table s) (t : Resolved s) : ∀ {E : Type} (env : List (Slot table s E))
    (ctx : List Binder) (callee : Bool), env.length = ctx.length → expr table.length ctx callee t = true → supportedWith table policy t = true →
      ∃ p, compileWith policy env t = some p := by
  induction t with
  | var j =>
    intro E env ctx callee same good safe
    change variables ctx callee j = true at good
    have valid := variables_bound ctx callee j good
    exact var_covers env j (same ▸ valid)
  | lit b => intro E env ctx callee same good safe; exact ⟨_,rfl⟩
  | emptyRecord => intro E env ctx callee same good safe; exact ⟨_,rfl⟩
  | lam b ih =>
    intro E env ctx callee same good safe
    have gb : expr table.length (.ordinary :: ctx) false b = true := good
    obtain ⟨p,hp⟩ := ih (mono env) (.ordinary :: ctx) false (by simp [mono,same]) gb safe
    exact ⟨lambda (castEnv (mono_decode env) p),by simp [compileWith,hp]; rfl⟩
  | app f a lf la =>
    intro E env ctx callee same good safe
    change (expr table.length ctx true f && expr table.length ctx false a) = true at good
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨s₁,s₂⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨p,hp⟩ := lf env ctx true same g₁ s₁
    obtain ⟨q,hq⟩ := la env ctx false same g₂ s₂
    exact ⟨app p q,by simp [compileWith,hp,hq]; rfl⟩
  | letE a b la lb =>
    intro E env ctx callee same good safe
    change (expr table.length ctx false a && expr table.length (.ordinary :: ctx) false b) = true at good
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨s₁,s₂⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨p,hp⟩ := la env ctx false same g₁ s₁
    obtain ⟨q,hq⟩ := lb (mono env) (.ordinary :: ctx) false (by simp [mono,same]) g₂ s₂
    obtain ⟨r,hr⟩ := lb (pushSaved env p) (.ordinary :: ctx) false (by simp [pushSaved,same]) g₂ s₂
    by_cases rigid : pureValue a = true
    · refine ⟨provedPureLet rigid p (castEnv (pushSaved_eq env p) r),?_⟩
      simp [compileWith,hp,rigid,hr]
      rfl
    · obtain ⟨s,hs⟩ := chooseLet_covered p (castEnv (mono_decode env) q) (fun _ =>
        (compileWith policy (pushSaved env p) b).map (castEnv (pushSaved_eq env p))) ⟨castEnv (pushSaved_eq env p) r,by simp [hr]⟩
      refine ⟨s,?_⟩
      simp [compileWith,hp,hq,rigid]
      exact hs
  | branch g a b lg la lb =>
    intro E env ctx callee same good safe
    change ((expr table.length ctx false g && expr table.length ctx false a) && expr table.length ctx false b) = true at good
    obtain ⟨g₁₂,g₃⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true_iff.mp g₁₂
    obtain ⟨s₁₂,s₃⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨s₁,s₂⟩ := Bool.and_eq_true_iff.mp s₁₂
    obtain ⟨p,hp⟩ := lg env ctx false same g₁ s₁
    obtain ⟨q,hq⟩ := la env ctx false same g₂ s₂
    obtain ⟨r,hr⟩ := lb env ctx false same g₃ s₃
    exact ⟨branch p q r,by simp [compileWith,hp,hq,hr]; rfl⟩
  | pair a b la lb =>
    intro E env ctx callee same good safe
    change (expr table.length ctx false a && expr table.length ctx false b) = true at good
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨s₁,s₂⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨p,hp⟩ := la env ctx false same g₁ s₁
    obtain ⟨q,hq⟩ := lb env ctx false same g₂ s₂
    exact ⟨pair p q,by simp [compileWith,hp,hq]; rfl⟩
  | fst a la =>
    intro E env ctx callee same good safe
    obtain ⟨p,hp⟩ := la env ctx false same good safe
    exact ⟨fst p,by simp [compileWith,hp]; rfl⟩
  | snd a la =>
    intro E env ctx callee same good safe
    obtain ⟨p,hp⟩ := la env ctx false same good safe
    exact ⟨snd p,by simp [compileWith,hp]; rfl⟩
  | field tag a la =>
    intro E env ctx callee same good safe
    obtain ⟨p,hp⟩ := la env ctx false same good safe
    exact ⟨field tag p,by simp [compileWith,hp]; rfl⟩
  | variant tag a la =>
    intro E env ctx callee same good safe
    obtain ⟨p,hp⟩ := la env ctx false same good safe
    exact ⟨variant tag p,by simp [compileWith,hp]; rfl⟩
  | record tag a b la lb =>
    intro E env ctx callee same good safe
    change (((C690.Fragment.labels (.record tag a b)).isSome &&
      expr table.length ctx false a) && expr table.length ctx false b) = true at good
    obtain ⟨sub,g₂⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨_,g₁⟩ := Bool.and_eq_true_iff.mp sub
    obtain ⟨s₁,s₂⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨p,hp⟩ := la env ctx false same g₁ s₁
    obtain ⟨q,hq⟩ := lb env ctx false same g₂ s₂
    exact ⟨record tag p q,by simp [compileWith,hp,hq]; rfl⟩
  | boundary g a la =>
    intro E env ctx callee same good safe
    contradiction
  | request op a la =>
    intro E env ctx callee same good safe
    change (decide (op < table.length) && expr table.length ctx false a) = true at good
    obtain ⟨bound,ga⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨r,hr⟩ := some_at table op (of_decide_eq_true bound)
    obtain ⟨q,hq⟩ := la env ctx false same ga safe
    obtain ⟨p,hp⟩ := chooseRequest_covered op q r hr
    refine ⟨p,?_⟩
    simp [compileWith,hq,hr] at ⊢
    exact hp
  | handler perm op a b c la lb lc =>
    intro E env ctx callee same good safe
    change (((decide (op < table.length) && expr table.length ctx false a) &&
      expr table.length (.ordinary :: ctx) false b) &&
      expr table.length (.ordinary :: .resume :: ctx) false c) = true at good
    obtain ⟨sub,gc⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨sub,gb⟩ := Bool.and_eq_true_iff.mp sub
    obtain ⟨bound,ga⟩ := Bool.and_eq_true_iff.mp sub
    obtain ⟨r,hr⟩ := some_at table op (of_decide_eq_true bound)
    change ((((table[op]?.map (fun d => (decide (d.locals = 0) || (policy d c).isSome))).getD true &&
      supportedWith table policy a) && supportedWith table policy b) && supportedWith table policy c) = true at safe
    obtain ⟨sAB,s₃⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨sA,s₂⟩ := Bool.and_eq_true_iff.mp sAB
    obtain ⟨sOp,s₁⟩ := Bool.and_eq_true_iff.mp sA
    have guard : (decide (r.locals = 0) || (policy r c).isSome) = true := by
      simpa [hr] using sOp
    have liftable : r.locals = 0 ∨ (policy r c).isSome = true :=
      (Bool.or_eq_true_iff.mp guard).elim (fun h => .inl (of_decide_eq_true h)) Or.inr
    obtain ⟨p,hp⟩ := la env ctx false same ga s₁
    obtain ⟨q,hq⟩ := lb (mono env) (.ordinary :: ctx) false (by simp [mono,same]) gb s₂
    obtain ⟨z,hz⟩ := lc (mono (mono env)) (.ordinary :: .resume :: ctx) false (by simp [mono,same]) gc s₃
    let eq₂ := Eq.trans (mono_decode (mono env)) (congrArg monoΓ (mono_decode env))
    obtain ⟨w,hw⟩ := chooseWith_covered policy c perm op p (castEnv (mono_decode env) q) (castEnv eq₂ z) r hr liftable
    refine ⟨w,?_⟩
    simp [compileWith,hp,hq,hz,hr] at ⊢
    exact hw

end Yulang.I144.C695.ShadowPolicy
