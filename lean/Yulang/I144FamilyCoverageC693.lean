import Yulang.I144FamilyCompileC693

/-! The domain argument is purely syntactic: unchanged F, table length
and the scope length. It never tests typing, generated constraints, or a
solver result. In particular unsupported family syntax is not a way of
hiding an uncovered case within F. -/
namespace Yulang.I144.C693.GenericFamily
open C690.Fragment (Binder expr variables)
open CommonEffectRequestGeneration (Computation Permission)
open Yulang.I143.C688
open Yulang.I141.C675 (Resolved)

variable {table : List (Decl n)}

theorem variables_bound (ctx : List Binder) (callee : Bool) (j : Nat)
    (h : variables ctx callee j = true) : j < ctx.length := by
  by_cases yes : j < ctx.length
  · exact yes
  · have none : ctx[j]? = none := List.getElem?_eq_none (Nat.le_of_not_gt yes)
    simp [variables,none] at h

theorem some_at (l : List A) (j : Nat) (h : j < l.length) : ∃ x, l[j]? = some x :=
  ⟨l[j],List.getElem?_eq_getElem h⟩

theorem var_covers (env : List (Slot table s E)) (j : Nat) (bound : j < env.length) :
    ∃ p, var env j = some p := by
  obtain ⟨slot,eq⟩ := some_at env j bound
  have h : (var env j).isSome = true := by simp [var_presence,eq]
  cases e : var env j with
  | none => simp [e] at h
  | some p => exact ⟨p,rfl⟩

theorem chooseHandler_covered (perm : Permission) (op : Nat)
    (aP : Packet table E Γ a) (bP : Packet table (Computation × E) (monoΓ Γ) b)
    (cP : Packet table (Computation × (Computation × E)) (monoΓ (monoΓ Γ)) c)
    (r : Decl n) (h : table[op]? = some r) (zero : r.locals = 0) :
    ∃ p, chooseHandler perm op aP bP cP (some r) h = some p := by
  by_cases yes : perm.allows r.key = true
  · exact ⟨handler perm op r h zero yes aP bP cP,by simp [chooseHandler,yes,zero]⟩
  · exact ⟨dead Γ _ (denied_no_typing (Γ := Γ) perm op r h (Bool.eq_false_iff.mpr yes)),by simp [chooseHandler,yes]⟩

theorem chooseRequest_covered (op : Nat) (p : Packet table E Γ a)
    (r : Decl n) (h : table[op]? = some r) :
    ∃ q, chooseRequest op p (some r) h = some q := ⟨_,rfl⟩

theorem chooseLet_covered (p : Packet table E Γ a)
    (mon : Packet table (Computation × E) (monoΓ Γ) b)
    (pol : Unit → Option (Packet table E (polyΓ Γ a) b))
    (ch : ∃ q, pol () = some q) :
    ∃ q, chooseLet p mon pol = some q := by
  obtain ⟨q,eq⟩ := ch
  by_cases yes : a.isValue = true
  · exact ⟨generalLet p q mon yes,by simp [chooseLet,yes,eq]⟩
  · exact ⟨computedLet p mon (Bool.eq_false_iff.mpr yes),by simp [chooseLet,yes]⟩

set_option maxHeartbeats 700000 in
theorem covers (t : Resolved s) : ∀ {E : Type} (env : List (Slot table s E))
    (ctx : List Binder) (callee : Bool), env.length = ctx.length → expr table.length ctx callee t = true → zeroHandlers table t = true →
      ∃ p, compile env t = some p := by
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
    exact ⟨lambda (castEnv (mono_decode env) p),by simp [compile,hp]; rfl⟩
  | app f a lf la =>
    intro E env ctx callee same good safe
    change (expr table.length ctx true f && expr table.length ctx false a) = true at good
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨s₁,s₂⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨p,hp⟩ := lf env ctx true same g₁ s₁
    obtain ⟨q,hq⟩ := la env ctx false same g₂ s₂
    exact ⟨app p q,by simp [compile,hp,hq]; rfl⟩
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
      simp [compile,hp,rigid,hr]
      rfl
    · obtain ⟨s,hs⟩ := chooseLet_covered p (castEnv (mono_decode env) q) (fun _ =>
        (compile (pushSaved env p) b).map (castEnv (pushSaved_eq env p))) ⟨castEnv (pushSaved_eq env p) r,by simp [hr]⟩
      refine ⟨s,?_⟩
      simp [compile,hp,hq,rigid]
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
    exact ⟨branch p q r,by simp [compile,hp,hq,hr]; rfl⟩
  | pair a b la lb =>
    intro E env ctx callee same good safe
    change (expr table.length ctx false a && expr table.length ctx false b) = true at good
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨s₁,s₂⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨p,hp⟩ := la env ctx false same g₁ s₁
    obtain ⟨q,hq⟩ := lb env ctx false same g₂ s₂
    exact ⟨pair p q,by simp [compile,hp,hq]; rfl⟩
  | fst a la =>
    intro E env ctx callee same good safe
    obtain ⟨p,hp⟩ := la env ctx false same good safe
    exact ⟨fst p,by simp [compile,hp]; rfl⟩
  | snd a la =>
    intro E env ctx callee same good safe
    obtain ⟨p,hp⟩ := la env ctx false same good safe
    exact ⟨snd p,by simp [compile,hp]; rfl⟩
  | field tag a la =>
    intro E env ctx callee same good safe
    obtain ⟨p,hp⟩ := la env ctx false same good safe
    exact ⟨field tag p,by simp [compile,hp]; rfl⟩
  | variant tag a la =>
    intro E env ctx callee same good safe
    obtain ⟨p,hp⟩ := la env ctx false same good safe
    exact ⟨variant tag p,by simp [compile,hp]; rfl⟩
  | record tag a b la lb =>
    intro E env ctx callee same good safe
    change (((C690.Fragment.labels (.record tag a b)).isSome &&
      expr table.length ctx false a) && expr table.length ctx false b) = true at good
    obtain ⟨sub,g₂⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨_,g₁⟩ := Bool.and_eq_true_iff.mp sub
    obtain ⟨s₁,s₂⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨p,hp⟩ := la env ctx false same g₁ s₁
    obtain ⟨q,hq⟩ := lb env ctx false same g₂ s₂
    exact ⟨record tag p q,by simp [compile,hp,hq]; rfl⟩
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
    simp [compile,hq,hr] at ⊢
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
    change ((((table[op]?.map (fun d => decide (d.locals = 0))).getD true &&
      zeroHandlers table a) && zeroHandlers table b) && zeroHandlers table c) = true at safe
    obtain ⟨sAB,s₃⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨sA,s₂⟩ := Bool.and_eq_true_iff.mp sAB
    obtain ⟨sOp,s₁⟩ := Bool.and_eq_true_iff.mp sA
    have localZero : r.locals = 0 := by simpa [hr] using sOp
    obtain ⟨p,hp⟩ := la env ctx false same ga s₁
    obtain ⟨q,hq⟩ := lb (mono env) (.ordinary :: ctx) false (by simp [mono,same]) gb s₂
    obtain ⟨z,hz⟩ := lc (mono (mono env)) (.ordinary :: .resume :: ctx) false (by simp [mono,same]) gc s₃
    let eq₂ := Eq.trans (mono_decode (mono env)) (congrArg monoΓ (mono_decode env))
    obtain ⟨w,hw⟩ := chooseHandler_covered perm op p (castEnv (mono_decode env) q) (castEnv eq₂ z) r hr localZero
    refine ⟨w,?_⟩
    simp [compile,hp,hq,hz,hr] at ⊢
    exact hw

end Yulang.I144.C693.GenericFamily
