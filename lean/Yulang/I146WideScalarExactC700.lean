import Yulang.I146WideScalarScopeC700

/-! All-result interpretation of every successful constrained walk,
including nested control, data and handlers with numbered arm slots. -/
namespace Yulang.I146.C700.Wide

open Yulang.I146.C700.BoolLedger (Plan ExactModels branch_models pair_models unary_model binary_model computed_let_model handler_models scoped_arm_models RootOK)

open Core.PresenceGeneration (Comp CompTerm TyTerm)
open CommonEffectRequestGeneration (Declarations Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port field_iff record_floor)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined merged data compile)
open Yulang.I146.C699.Local.GroundScope
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I145.C697.Emitter (eqTy_sound eqRow_sound)
open Yulang.I145.C697.Emitter.Data (project_first project_second)
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Common (rowJoin rowEmpty)

set_option maxHeartbeats 9000000

theorem walk_exact (gate : Gate n) (cert : GateSound gate) (table : Declarations Empty) (t : Resolved s) (Γ : List (Code n))
    (first last : Nat) (ret : Plan n) (good : Env first Γ)
    (ran : walk gate table Γ t first = some (ret,last)) :
    ∀ ρ : Port n → Computation, ExactModels table Γ t ret ρ := by
  induction t generalizing Γ first last ret with
  | branch g a b hg ha hb =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨c,j,guard,flag,need,l,k,left,r,z,right,rfl,rfl⟩ := ran
    have G := walk_visited_bounds _ _ _ _ _ _ _ good guard
    have B := walk_visited_bounds _ _ _ _ _ _ _ (env_mono G.1 good) left
    intro ρ
    exact branch_models _ _ _ _ _ _ _ _ _ _ need
      (hg _ _ _ _ good guard ρ) (ha _ _ _ _ (env_mono G.1 good) left ρ)
      (hb _ _ _ _ (env_mono (Nat.le_trans G.1 B.1) good) right ρ)
  | pair a b ha hb =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,j,A,y,k,B,rfl,rfl⟩ := ran
    have cut := walk_visited_bounds _ _ _ _ _ _ _ good A
    intro ρ
    exact pair_models _ _ _ _ _ _ _ (ha _ _ _ _ good A ρ) (hb _ _ _ _ (env_mono cut.1 good) B ρ)
  | fst a ha =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,j,A,rest⟩ := ran
    split at rest
    · rename_i l r shape
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj rest.symm)
      intro ρ
      refine unary_model (ha _ _ _ _ good A ρ) (fun o h => ?_) (fun min => ?_)
      · obtain ⟨a,b,e,t,_⟩ := (Typing.fst_iff _ _ _ _).mp h
        exact ⟨_,t⟩
      · have e : valCode s ρ x.code =
            (Common.pair (l.eval Common.model (decode s ρ)) (r.eval Common.model (decode s ρ)),
              x.code.row.eval Common.model (decode s ρ)) := by
          unfold valCode CompTerm.eval
          rw [shape]
          rfl
        rw [e] at min
        exact project_first _ _ _ _ _ _ min
    · cases rest
  | snd a ha =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,j,A,rest⟩ := ran
    split at rest
    · rename_i l r shape
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj rest.symm)
      intro ρ
      refine unary_model (ha _ _ _ _ good A ρ) (fun o h => ?_) (fun min => ?_)
      · obtain ⟨a,b,e,t,_⟩ := (Typing.snd_iff _ _ _ _).mp h
        exact ⟨_,t⟩
      · have e : valCode s ρ x.code =
            (Common.pair (l.eval Common.model (decode s ρ)) (r.eval Common.model (decode s ρ)),
              x.code.row.eval Common.model (decode s ρ)) := by
          unfold valCode CompTerm.eval
          rw [shape]
          rfl
        rw [e] at min
        exact project_second _ _ _ _ _ _ min
    · cases rest
  | record tag a b ha hb =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,j,A,y,k,B,finish⟩ := ran
    split at finish
    · rename_i width
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj finish.symm)
      have cut := walk_visited_bounds _ _ _ _ _ _ _ good A
      intro ρ
      refine binary_model (ha _ _ _ _ good A ρ) (hb _ _ _ _ (env_mono cut.1 good) B ρ) ?_ ?_
      · intro out seen
        obtain ⟨a,b,l,r,_,_⟩ := (Typing.record_iff _ _ _ _ _ _).mp seen
        exact ⟨⟨a,l⟩,⟨b,r⟩⟩
      · intro el er out
        have exactRecord := record_code_min tag el er (record_floor ρ _ y.code.ty width) out
        have eq : valCode s ρ (data (.record tag) x.code y.code) =
            (Common.record tag (valCode s ρ x.code).1 (valCode s ρ y.code).1,
              rowJoin (valCode s ρ x.code).2 (valCode s ρ y.code).2) :=
          Prod.ext rfl (ground_row_join s ρ _ _)
        rw [eq]
        exact exactRecord
    · cases finish
  | field tag a ha =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,j,A,term,field,rfl,rfl⟩ := ran
    intro ρ
    refine unary_model (ha _ _ _ _ good A ρ) (fun o h => ?_) (fun m =>
      field_code_min tag _ m (field_iff ρ s tag x.code.ty term field))
    obtain ⟨t,e,c,_⟩ := (Typing.field_iff _ _ _ _ _).mp h
    exact ⟨_,c⟩
  | variant tag a ha =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,j,A,rfl,rfl⟩ := ran
    intro ρ
    refine unary_model (ha _ _ _ _ good A ρ) (fun o h => ?_) (variant_code_min tag)
    obtain ⟨_,c,_⟩ := (Typing.variant_iff _ _ _ _ _).mp h
    exact ⟨_,c⟩
  | app a b ha hb =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨f,j,A,x,k,B,finish⟩ := ran
    split at finish
    · rename_i dom req result latency arrow
      split at finish
      · rename_i applies
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj finish.symm)
        have before := walk_visited_bounds _ _ _ _ _ _ _ good A
        intro ρ
        refine binary_model (ha _ _ _ _ good A ρ) (hb _ _ _ _ (env_mono before.1 good) B ρ) ?_ ?_
        · intro o h
          obtain ⟨a,b,e,f,x,_⟩ := (Typing.app_iff _ _ _ _ _).mp h
          exact ⟨⟨_,f⟩,⟨_,x⟩⟩
        · intro minF minX out
          let domain : Code n := ⟨dom,req⟩
          have fn : valCode s ρ f.code =
              fnValue (valCode s ρ domain) (valCode s ρ ⟨result,latency⟩)
                (f.code.row.eval Common.model (decode s ρ)) := by
            unfold valCode CompTerm.eval
            rw [arrow]
            rfl
          have fits : Comp.le Common.model (valCode s ρ x.code) (valCode s ρ domain) :=
            cert x.code domain applies (decode s ρ)
          rw [fn] at minF
          have same : valCode s ρ ⟨result,joined f.code.row latency⟩ =
              evalRows (f.code.row.eval Common.model (decode s ρ)) (valCode s ρ ⟨result,latency⟩) :=
            Prod.ext rfl (ground_row_join s ρ _ _)
          rw [same]
          exact Subtype.known_application_le_source minF minX fits out
      · cases finish
    · cases finish
  | letE a b ha hb =>
    simp only [walk] at ran
    split at ran
    · cases ran
    · rename_i ordinary
      simp only [bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
      obtain ⟨x,j,A,y,k,B,rfl,rfl⟩ := ran
      have cut := walk_visited_bounds _ _ _ _ _ _ _ good A
      intro ρ
      exact computed_let_model _ _ _ _ _ _ _ (Bool.eq_false_iff.mpr ordinary)
        (ha _ _ _ _ good A ρ) (hb _ _ _ _ (env_cons (code_pure cut.2.1) (env_mono cut.1 good)) B ρ)
  | request op a ha =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,j,A,d,located,c,operated,rfl,rfl⟩ := ran
    intro ρ
    refine unary_model (ha _ _ _ _ good A ρ) (fun o h => ?_)
      (fun m => emitted_request_exact table ρ _ op d located _ m operated)
    obtain ⟨sg,atS,locals,row,arg,_,_⟩ := (Typing.request_iff _ _ _ _ _).mp h
    exact ⟨_,arg⟩
  | handler perm op a b c ha hb hc =>
    simp only [walk,bind,Option.bind_eq_some_iff] at ran
    obtain ⟨d,found,rest⟩ := ran
    split at rest
    · rename_i permit
      simp only [Option.bind_eq_some_iff,Prod.exists] at rest
      obtain ⟨x,i,A,ret,j,B,arg,cont,ports,arm,k,C,finish⟩ := rest
      split at finish
      · cases finish
      · rename_i noEscape
        simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at finish
        obtain ⟨rem,printed,rfl,rfl⟩ := finish
        have AI := walk_visited_bounds _ _ _ _ _ _ _ good A
        let retEnv := CompTerm.pure x.code.ty :: Γ
        have safeRet : Env i retEnv := env_cons (code_pure AI.2.1) (env_mono AI.1 good)
        have BJ := walk_visited_bounds _ _ _ _ _ _ _ safeRet B
        have jSafe := env_mono (Nat.le_trans AI.1 BJ.1) good
        have aSafe := code_mono BJ.1 AI.2
        have locals := handler_bounds d aSafe ports
        have opSafe := env_cons locals.1 (env_cons locals.2 (env_mono (Nat.le_succ _) jSafe))
        have noLocal : Yulang.I146.C699.Local.localKey j ∉ codeSlots arm.code := by
          exact fun m => noEscape (List.contains_iff_mem.mpr m)
        intro ρ
        exact handler_models table Γ d op found perm permit a b c x ret arm ρ
          (ha _ _ _ _ good A ρ) (hb _ _ _ _ safeRet B ρ)
          (scoped_arm_models table Γ d x.code arg cont arm c j jSafe aSafe ports noLocal
            (fun v => hc _ _ _ _ opSafe C v) ρ) rem printed
    · cases rest
  | _ =>
    obtain ⟨⟨code,k⟩,hit,⟨rfl,rfl⟩⟩ := Option.map_eq_some_iff.mp ran
    intro ρ out
    refine (successful_ground_walk_all_models _ _ _ _ _ _ good hit ρ out).trans ?_
    exact ⟨fun h => ⟨by simp [RootOK],h⟩,And.right⟩

end Yulang.I146.C700.Wide
