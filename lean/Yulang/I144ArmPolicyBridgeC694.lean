import Yulang.I144MixedPolicyFiniteC694

namespace Yulang.I144.C694.Policy
open C693.GenericFamily
open CommonEffectRequestGeneration (Computation Permission)
open Yulang.I141.C675 (Resolved)

variable {table : List (Decl n)} {Γ : Decoder n s E}

theorem choose_upstream (c : Resolved s) (perm : Permission) (op : Nat)
    (act : Packet table E Γ a) (ret : Packet table (Computation × E) (monoΓ Γ) b)
    (arm : Packet table (Computation × (Computation × E)) (monoΓ (monoΓ Γ)) c.embed)
    (slot : Option (Decl n)) (h : table[op]? = slot) :
    chooseWith discoverPlus c perm op act ret arm slot h =
      chooseHandlerPlus c perm op act ret arm slot h := by cases slot <;> rfl

theorem compile_upstream (t : Resolved s) : ∀ {E : Type} (env : List (Slot table s E)),
    compileWith discoverPlus env t = compilePlus env t := by
  induction t with
  | var j | lit j => intro E env; rfl
  | emptyRecord => intro E env; rfl
  | lam a ia | fst a ia | snd a ia | variant _ a ia | field _ a ia | request _ a ia =>
    intro E env; simp only [compileWith,compilePlus,ia] <;> rfl
  | app a b ia ib | pair a b ia ib | record _ a b ia ib | letE a b ia ib =>
    intro E env; simp only [compileWith,compilePlus,ia,ib] <;> rfl
  | branch a b c ia ib ic =>
    intro E env; simp only [compileWith,compilePlus,ia,ib,ic] <;> rfl
  | boundary _ _ _ => intro E env; rfl
  | handler p j a b c ia ib ic =>
    intro E env; simp only [compileWith,compilePlus,ia,ib,ic,choose_upstream] <;> rfl


theorem support_upstream (t : Resolved s) :
    supportedWith table discoverPlus t = supportedHandlers table t := by
  induction t <;> simp only [supportedWith,supportedHandlers, *]

theorem support_mono (old new : ArmPolicy table s)
    (included : ∀ r c, (old r c).isSome = true → (new r c).isSome = true)
    (t : Resolved s) (h : supportedWith table old t = true) :
    supportedWith table new t = true := by
  induction t with
  | var _ | lit _ | emptyRecord => rfl
  | lam a ia | request _ a ia | fst a ia | snd a ia | variant _ a ia | field _ a ia | boundary _ a ia =>
    exact ia h
  | app a b ia ib | pair a b ia ib | record _ a b ia ib | letE a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ia ha,ib hb⟩
  | branch a b c ia ib ic =>
    obtain ⟨ab,hc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ab
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ia ha,ib hb⟩,ic hc⟩
  | handler p op a b c ia ib ic =>
    simp only [supportedWith] at h ⊢
    obtain ⟨abc,hc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ab,hb⟩ := Bool.and_eq_true_iff.mp abc
    obtain ⟨ht,ha⟩ := Bool.and_eq_true_iff.mp ab
    have ht' : ((table[op]?).map (fun r => decide (r.locals = 0) || (new r c).isSome)).getD true = true := by
      cases atOp : table[op]? with
      | none => rfl
      | some r =>
        change (decide (r.locals = 0) || (new r c).isSome) = true
        rw [atOp] at ht
        change (decide (r.locals = 0) || (old r c).isSome) = true at ht
        exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp ht).elim Or.inl (fun x => Or.inr (included r c x)))
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ht',ia ha⟩,ib hb⟩,ic hc⟩

theorem mixed_support_includes_old (i : Yulang.I142.C677.Input s)
    (old : C693.GroundSchema.Plus.supported i = true) : Mixed.supported i = true := by
  unfold Mixed.supported
  apply support_mono discoverPlus Mixed.discoverMixed
  · intro r c present
    cases eq : discoverPlus (table := C693.GroundSchema.schema i.declarations) r c with
    | none => simp [eq] at present
    | some w => simp [Mixed.discoverMixed,eq]
  · rw [support_upstream]
    exact old

theorem verifier_upstream (ds : CommonEffectRequestGeneration.Declarations Empty)
    (cut : Nat) (pool : List Closed) (env : List Output) (t : Resolved s) :
    verifyWith ds reifyArm cut pool env t = verifySearch ds cut pool env t := by
  induction t generalizing env with
  | var j | lit j | emptyRecord => rfl
  | lam a ia | fst a ia | snd a ia | field _ a ia | variant _ a ia | request _ a ia =>
    simp only [verifyWith,verifySearch,ia] <;> rfl
  | app a b ia ib | pair a b ia ib | record _ a b ia ib | letE a b ia ib =>
    simp only [verifyWith,verifySearch,ia,ib] <;> rfl
  | branch a b c ia ib ic =>
    simp only [verifyWith,verifySearch,ia,ib,ic] <;> rfl
  | boundary _ _ _ => rfl
  | handler p j a b c ia ib ic =>
    simp only [verifyWith,verifySearch,ia,ib,ic] <;> rfl


theorem old_probe_exact (cut credit : Nat) (i : Yulang.I142.C677.Input s) :
    runWith cut credit i reifyArm = probeSearch cut credit i := by
  simp only [runWith,probeSearch,builtinWith,builtinSearch,verifier_upstream]

end Yulang.I144.C694.Policy
