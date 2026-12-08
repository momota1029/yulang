import Yulang.I146GroundDataRulesC699

/-! Exact all-results interpretation for *every successful scalar ground
walk*, including arbitrary table sizes, scopes, source environments,
nested handler arms and valuations. The binder scope is justified by
the actual traversed cutoff, independent of source typing. -/
namespace Yulang.I146.C699.Local.GroundScope

open Core.PresenceGeneration (Comp CompTerm TyTerm)
open CommonEffectRequestGeneration (Declarations Computation)
open CommonEffectRecursiveSource (Typing Binding Expr)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined merged compile)
open Yulang.I146.C698.Shared.Assembly (field_iff record_floor)
open Yulang.I144.C690.LetComposition (Minimum computed_let_minimum)
open Yulang.I144.C690.HandlerComposition (operation)
open Yulang.I145.C697.Emitter (eqTy_sound eqRow_sound)
open Yulang.I145.C697.Emitter.Data (pair_minimum project_first project_second branch_minimum)
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I143.C679.PurePairLet (mono_var)
open Common (rowJoin rowEmpty)

set_option maxHeartbeats 6500000

theorem successful_ground_walk_all_models (table : Declarations Empty) (t : Resolved s)
    (Γ : List (Code n)) (first last : Nat) (q : Code n)
    (good : Env first Γ) (ran : compile table Γ t first = some (q,last)) :
    ∀ (γ : Port n → Computation),
      Minimum (signatures table) (arity s γ Γ) t.embed (valCode s γ q) := by
  induction t generalizing Γ first last q with
  | var i =>
    simp only [compile,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨c,found,rfl,rfl⟩ := ran
    intro γ out
    exact mono_var (by simp [arity,found])
  | lit b =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
    exact fun γ out => Typing.lit_iff _ _ _ out
  | emptyRecord =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
    exact fun γ out => Typing.emptyRecord_iff _ _ out
  | lam _ _ | boundary _ _ _ => cases ran
  | pair a b ha hb =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,firstHit,y,j,secondHit,rfl,rfl⟩ := ran
    have s₀ := (ground_visited_bounds table a Γ _ _ _ good firstHit).1
    intro γ out
    have model :=
      pair_minimum (signatures table) (arity s γ Γ) a.embed b.embed _ _
        (ha _ _ _ _ good firstHit γ) (hb _ _ _ _ (env_mono s₀ good) secondHit γ) out
    have codeEq : valCode s γ (Yulang.I146.C698.Shared.Assembly.Ground.data .pair x y) =
        (Common.pair (valCode s γ x).1 (valCode s γ y).1,rowJoin (valCode s γ x).2 (valCode s γ y).2) :=
      Prod.ext rfl (ground_row_join s γ x.row y.row)
    change Typing _ _ (.pair a.embed b.embed) out ↔ Comp.le Common.model
      (valCode s γ (Yulang.I146.C698.Shared.Assembly.Ground.data .pair x y)) out
    rw [codeEq]
    exact model
  | fst a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,hit,res⟩ := ran
    split at res
    · rename_i l r head
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj res.symm)
      intro γ
      have inner := ha _ _ _ _ good hit γ
      have e : valCode s γ x =
          (Common.pair (l.eval Common.model (decode s γ)) (r.eval Common.model (decode s γ)),
            x.row.eval Common.model (decode s γ)) := by
        unfold valCode CompTerm.eval
        rw [head]
        rfl
      rw [e] at inner
      exact project_first _ _ _ _ _ _ inner
    · cases res
  | snd a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,hit,res⟩ := ran
    split at res
    · rename_i l r head
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj res.symm)
      intro γ
      have inner := ha _ _ _ _ good hit γ
      have e : valCode s γ x =
          (Common.pair (l.eval Common.model (decode s γ)) (r.eval Common.model (decode s γ)),
            x.row.eval Common.model (decode s γ)) := by
        unfold valCode CompTerm.eval
        rw [head]
        rfl
      rw [e] at inner
      exact project_second _ _ _ _ _ _ inner
    · cases res
  | record tag a b ha hb =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,aHit,y,j,bHit,done⟩ := ran
    split at done
    · rename_i width
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done.symm)
      intro γ out
      have iSafe := (ground_visited_bounds table a Γ _ _ _ good aHit).1
      have model :=
        record_code_min tag (ha _ _ _ _ good aHit γ)
          (hb _ _ _ _ (env_mono iSafe good) bHit γ) (record_floor γ _ y.ty width) out
      have codeEq : valCode s γ (Yulang.I146.C698.Shared.Assembly.Ground.data (.record tag) x y) =
          (Common.record tag (valCode s γ x).1 (valCode s γ y).1,rowJoin (valCode s γ x).2 (valCode s γ y).2) :=
        Prod.ext rfl (ground_row_join s γ x.row y.row)
      change Typing _ _ (.record tag a.embed b.embed) out ↔ Comp.le Common.model
        (valCode s γ (Yulang.I146.C698.Shared.Assembly.Ground.data (.record tag) x y)) out
      rw [codeEq]
      exact model
    · cases done
  | field tag a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,hit,t,field,rfl,rfl⟩ := ran
    intro γ
    exact field_code_min tag _ (ha _ _ _ _ good hit γ) (field_iff γ s tag x.ty t field)
  | variant tag a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,hit,rfl,rfl⟩ := ran
    intro γ
    exact variant_code_min tag (ha _ _ _ _ good hit γ)
  | branch g a b hg ha hb =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨c,i,hc,done⟩ := ran
    split at done
    · rename_i ctor
      simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at done
      obtain ⟨x,j,hit,y,k,right,rfl,rfl⟩ := done
      have G := (ground_visited_bounds table g Γ _ _ _ good hc).1
      have L := (ground_visited_bounds table a Γ _ _ _ (env_mono G good) hit).1
      intro γ
      have boolG : Common.Subtype (valCode s γ c).1 (.base .bool) := by
        change Common.Subtype (c.ty.eval Common.model (decode s γ)) _
        rw [eqTy_sound _ _ ctor]
        exact Common.subtype_refl _
      have start := branch_minimum _ _ _ _ _ _ _ _
        (hg _ _ _ _ good hc γ) boolG
        (ha _ _ _ _ (env_mono G good) hit γ) (hb _ _ _ _ (env_mono (Nat.le_trans G L) good) right γ)
      have rows :
          (joined c.row (joined x.row y.row)).eval Common.model (decode s γ) =
          rowJoin (valCode s γ c).2 (rowJoin (valCode s γ x).2 (valCode s γ y).2) := by
        rw [ground_row_join,ground_row_join]
        rfl
      have equivalence := merged_value s γ x.ty y.ty
      exact min_mutual start ⟨equivalence.2,rows.symm ▸ Common.rowLe_refl _⟩
        ⟨equivalence.1,rows ▸ Common.rowLe_refl _⟩
    · cases done
  | app f x hf hx =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨callee,i,fHit,argument,j,xHit,done⟩ := ran
    have F := (ground_visited_bounds table f Γ _ _ _ good fHit).1
    split at done
    · rename_i dom req result latency arrow
      split at done
      · rename_i applies
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done.symm)
        intro γ out
        have eq := Bool.and_eq_true_iff.mp applies
        have fit : valCode s γ argument =
            (dom.eval Common.model (decode s γ),req.eval Common.model (decode s γ)) := by
          unfold valCode CompTerm.eval
          rw [eqTy_sound _ _ eq.1,eqRow_sound _ _ eq.2]
        have fnShape : valCode s γ callee =
            fnValue (valCode s γ argument) (valCode s γ ⟨result,latency⟩)
              (callee.row.eval Common.model (decode s γ)) := by
          rw [fit]
          unfold valCode CompTerm.eval
          rw [arrow]
          rfl
        have fn := hf _ _ _ _ good fHit γ
        rw [fnShape] at fn
        have step := applied_known_exact fn (hx _ _ _ _ (env_mono F good) xHit γ) out
        have same : valCode s γ ⟨result,joined callee.row latency⟩ =
            evalRows (callee.row.eval Common.model (decode s γ)) (valCode s γ ⟨result,latency⟩) :=
          Prod.ext rfl (ground_row_join s γ _ _)
        change Typing _ _ (.app f.embed x.embed) out ↔ Comp.le Common.model (valCode s γ ⟨result,joined callee.row latency⟩) out
        rw [same]
        exact step
      · cases done
    · cases done
  | letE a b ha hb =>
    simp only [compile] at ran
    split at ran
    · cases ran
    · rename_i ordinary
      simp only [bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
      obtain ⟨x,i,hit,y,j,body,rfl,rfl⟩ := ran
      have X := ground_visited_bounds table a Γ _ _ _ good hit
      intro γ out
      have computed : a.embed.isValue = false := Bool.eq_false_iff.mpr ordinary
      have step := computed_let_minimum (signatures table) (arity s γ Γ) _ _ computed _ _
        (ha _ _ _ _ good hit γ) (hb _ _ _ _ (env_cons (code_pure X.2.1) (env_mono X.1 good)) body γ) out
      have same : valCode s γ ⟨y.ty,joined x.row y.row⟩ =
          ((valCode s γ y).1,rowJoin (valCode s γ x).2 (valCode s γ y).2) :=
        Prod.ext rfl (ground_row_join s γ _ _)
      change Typing _ _ (.letE a.embed b.embed) out ↔ Comp.le Common.model (valCode s γ ⟨y.ty,joined x.row y.row⟩) out
      rw [same]
      exact step
  | request op a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨arg,i,hit,d,located,r,found,rfl,rfl⟩ := ran
    intro γ
    exact emitted_request_exact table γ _ op d located _ (ha _ _ _ _ good hit γ) found
  | handler perm op a b c ha hb hc =>
    simp only [compile,bind,Option.bind_eq_some_iff] at ran
    obtain ⟨d,look,done⟩ := ran
    split at done
    · rename_i permit
      simp only [Option.bind_eq_some_iff,Prod.exists] at done
      obtain ⟨x,i,acted,ret,j,returned,arg,cont,ports,arm,k,armed,done⟩ := done
      split at done
      · cases done
      · rename_i noEscape
        simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at done
        obtain ⟨rest,remaining,rfl,rfl⟩ := done
        have X := ground_visited_bounds table a Γ _ _ _ good acted
        let retEnv := CompTerm.pure x.ty :: Γ
        have envOk : Env i retEnv := env_cons (code_pure X.2.1) (env_mono X.1 good)
        have B := ground_visited_bounds table b retEnv _ _ _ envOk returned
        have xScope := code_mono B.1 X.2
        have localPorts := handler_bounds d xScope ports
        have ctxScope : Env j Γ := env_mono (Nat.le_trans X.1 B.1) good
        have OpScope : Env (j+1) (arg::cont::Γ) := env_cons localPorts.1
          (env_cons localPorts.2 (env_mono (Nat.le_succ _) ctxScope))
        intro γ
        refine ground_handler_join s γ table _ d op look perm permit _ _ _ x ret arm
          (ha _ _ _ _ good acted γ) (hb _ _ _ _ envOk returned γ) ?_ rest remaining
        intro locals
        obtain ⟨fresh,argEq,contEq⟩ := opened_arm_matches s γ d j xScope ports locals
        have side := hc _ _ _ _ OpScope armed (Yulang.I146.C699.Local.plug γ j fresh)
        change Minimum (signatures table)
          (.mono (valCode s (Yulang.I146.C699.Local.plug γ j fresh) arg) ::
           .mono (valCode s (Yulang.I146.C699.Local.plug γ j fresh) cont) ::
           arity s (Yulang.I146.C699.Local.plug γ j fresh) Γ) _
          (valCode s (Yulang.I146.C699.Local.plug γ j fresh) arm) at side
        have absent : Yulang.I146.C699.Local.localKey j ∉ codeSlots arm := by
          exact fun h => noEscape (List.contains_iff_mem.mpr h)
        rw [argEq,contEq,earlier_context_unchanged s γ j fresh Γ ctxScope,
          ground_changed_unused s γ j fresh arm absent] at side
        exact side
    · cases done

end Yulang.I146.C699.Local.GroundScope
