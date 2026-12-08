import Yulang.I146CorrelatedClosureDraftC699

/-! A returned local lambda exposes its own callee as data. The comparison
uses the actual generated code and does not quantify over two independent
callee copies. We prove all declared output types and effects. -/
namespace Yulang.I146.C699.Local

open Core.PresenceGeneration (Comp CompTerm TyTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding Expr)
open Yulang.I142.C677 (Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port conjunction CallArrows conjunction_is_lower_for_all)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I145.C697.Arrow (fnValue evalRows arrow_le)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I145.C697.ActionScope (join_down)
open Common (rowJoin rowEmpty)

def resPair (x y : Computation) : Computation := (Common.pair x.1 y.1,rowJoin x.2 y.2)

theorem resPair_mono {a a' b b' : Computation} (l : Comp.le Common.model a a')
    (r : Comp.le Common.model b b') : Comp.le Common.model (resPair a b) (resPair a' b') :=
  ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨l.1,r.1⟩,join_down l.2 r.2⟩

theorem returning_body_models (Γ : List (Binding 1)) (f out : Computation) :
    Typing [] (.mono f :: Γ) returningBody.embed out ↔
      ∃ r, Common.Subtype f.1 (Comp.arrow Common.model u r) ∧
        Comp.le Common.model (resPair f (evalRows f.2 r)) out := by
  change Typing [] (.mono f :: Γ) (.pair (.var 0) (.app (.var 0) (.lit .unit))) out ↔ _
  rw [Typing.pair_iff]
  have call out := exact_call_shape (S := []) (Γ := .mono f :: Γ) (f := .var 0) (x := .lit .unit)
    (fun _ => mono_var (i := 0) (v := f) rfl) (fun o => Typing.lit_iff _ _ _ o) out
  constructor
  · rintro ⟨l,r,lTyped,rTyped,upper⟩
    have lower := (mono_var rfl).mp lTyped
    obtain ⟨w,valid,res⟩ := (call _).mp rTyped
    exact ⟨w,valid,le_trans _ (resPair l r) _ (resPair_mono lower res) upper⟩
  · rintro ⟨r,valid,res⟩
    exact ⟨f,evalRows f.2 r,(mono_var rfl).mpr (comp_refl _),(call _).mpr ⟨r,valid,comp_refl _⟩,res⟩

theorem returning_lambda_models (Γ : List (Binding 1)) (out : Computation) :
    Typing [] Γ (.lam returningBody.embed) out ↔
      ∃ x r, Common.Subtype x.1 (Comp.arrow Common.model u r) ∧
       Comp.le Common.model (fnValue x (resPair x (evalRows x.2 r)) rowEmpty) out := by
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨x,res,t,upper⟩
    obtain ⟨r,valid,under⟩ := (returning_body_models Γ x res).mp t
    exact ⟨x,r,valid,le_trans _ _ _
      ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,under,Common.rowLe_refl _⟩) upper⟩
  · rintro ⟨x,r,valid,upper⟩
    exact ⟨x,_,(returning_body_models Γ x _).mpr ⟨r,valid,comp_refl _⟩,upper⟩

def box (j : Nat) : Code 1 := .var (.param (.site j))
def oneCall : Yulang.I146.C698.Shared.Assembly.Call 1 := ⟨.pure (.base .unit),1⟩
def innerBody : Code 1 :=
  ⟨.pair (box 0).ty (box 1).ty,.join (box 0).row (.join (box 0).row (box 1).row)⟩
def inner : Code 1 := correlatedArrow 0 [oneCall] innerBody

theorem before_returning (γ : Port 1 → Computation) (out : Computation) :
    BeforeLocal 1 γ 0 [oneCall] innerBody out ↔
     ∃ x, Common.Subtype x.1 (Comp.arrow Common.model u (γ (.site 1))) ∧
       Comp.le Common.model (fnValue x (resPair x (evalRows x.2 (γ (.site 1)))) rowEmpty) out := by
  constructor
  · rintro ⟨x,holds,res⟩
    exact ⟨x,holds oneCall List.mem_cons_self,res⟩
  · rintro ⟨x,holds,res⟩
    refine ⟨x,fun c m => ?_,res⟩
    obtain rfl := List.mem_singleton.mp m
    exact holds

theorem returning_lambda_code (Γ : List (Binding 1)) (out : Computation) :
    Typing [] Γ (.lam returningBody.embed) out ↔
      ∃ γ : Port 1 → Computation, Comp.le Common.model (inner.eval Common.model (decode 1 γ)) out := by
  have surface : Yulang.I145.C697.Surface.Existing innerBody.ty := .pair (.var _) (.var _)
  rw [returning_lambda_models]
  constructor
  · rintro ⟨x,r,call,result⟩
    let γ : Port 1 → Computation := fun _ => r
    have inOld := (before_returning γ out).mpr ⟨x,call,result⟩
    obtain ⟨p,found⟩ := (correlated_local_exact 1 γ 0 [oneCall] innerBody rfl surface out).mp inOld
    exact ⟨plug γ 0 p,found⟩
  · rintro ⟨γ,on⟩
    have same : plug γ 0 (γ (.site 0)) = γ := by
      funext q
      by_cases k : q = .site 0
      · subst q
        exact plug_at _ _ _
      · exact plug_else _ _ _ _ k
    have lowered : AfterLocal 1 γ 0 inner out := ⟨γ (.site 0),same.symm ▸ on⟩
    obtain ⟨x,h,r⟩ := (before_returning γ out).mp
      ((correlated_local_exact 1 γ 0 [oneCall] innerBody rfl surface out).mpr lowered)
    exact ⟨x,γ (.site 1),h,r⟩

def shell (r : Computation) (e : Common.Row) : Computation :=
  (conjunction (CallArrows [(u,r)]),e)

def escapingCode : Code 1 :=
  let cap : Name (Port 1) := .param .argument
  let a := box 2
  let requirement : TyTerm (Name (Port 1)) := .inter (.arrow (.base .unit) .empty a.ty a.row) .top
  .pure (.arrow requirement (.var cap) (.pair inner.ty a.ty) (.join (.var cap) a.row))

theorem escaping_actual_draft :
    correlatedDraft (Program.ground (n := 1) escapingReturning) = some ⟨[],escapingCode⟩ := rfl

def fullRead (γ : Port 1 → Computation) : Computation :=
  fnValue (shell (γ (.site 2)) (γ .argument).2)
    (resPair (inner.eval Common.model (decode 1 γ)) (evalRows (γ .argument).2 (γ (.site 2)))) rowEmpty

theorem escaping_code_eval (γ : Port 1 → Computation) :
    escapingCode.eval Common.model (decode 1 γ) = fullRead γ := by
  let s := shell (γ (.site 2)) (γ .argument).2
  let a := inner.eval Common.model (decode 1 γ)
  let b := evalRows (γ .argument).2 (γ (.site 2))
  change fnValue s (Common.pair a.1 b.1,b.2) rowEmpty = fnValue s (Common.pair a.1 b.1,rowJoin rowEmpty b.2) rowEmpty
  have h : rowJoin rowEmpty b.2 = b.2 := Yulang.I145.C697.Emitter.join_empty_left _
  rw [h]

theorem inner_independent_of_outer (x y : Port 1 → Computation)
    (a : x (.site 0) = y (.site 0)) (b : x (.site 1) = y (.site 1)) :
    inner.eval Common.model (decode 1 x) = inner.eval Common.model (decode 1 y) := by
  have body (γ : Port 1 → Computation) : inner.eval Common.model (decode 1 γ) =
      inner.eval Common.model (decode 1 (fun
        | .site 0 => γ (.site 0)
        | .site 1 => γ (.site 1)
        | _ => u)) := rfl
  rw [body x,body y]
  congr 2
  funext k
  cases k with
  | site i =>
    cases i with
    | zero => exact a
    | succ i =>
      cases i with
      | zero => exact b
      | succ _ => rfl
  | _ => rfl

theorem escaping_source_all_types (out : Computation) :
    Declarative escapingReturning out ↔
      ∃ γ : Port 1 → Computation, Comp.le Common.model (fullRead γ) out := by
  change Typing [] [] (.lam (.pair (.lam returningBody.embed) (.app (.var 0) (.lit .unit)))) out ↔ _
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨f,res,typed,seen⟩
    obtain ⟨l,r,tl,tr,bound⟩ := (Typing.pair_iff _ _ _ _ _).mp typed
    obtain ⟨localEnv,fromLocal⟩ := (returning_lambda_code [.mono f] l).mp tl
    obtain ⟨w,applies,after⟩ :=
      (exact_call_shape (fun _ => mono_var (i := 0) (v := f) rfl)
        (fun o => Typing.lit_iff _ _ _ o) r).mp tr
    let γ : Port 1 → Computation
      | .argument => f
      | .site 2 => w
      | k => localEnv k
    have shared : Comp.le Common.model f (shell w f.2) :=
      ⟨(conjunction_is_lower_for_all _ _).mpr (fun a ha => by
        have e : a = Comp.arrow Common.model u w := List.mem_singleton.mp ha
        exact e.symm ▸ applies),Common.rowLe_refl _⟩
    have sameLocal := inner_independent_of_outer γ localEnv rfl rfl
    have smaller : Comp.le Common.model
        (resPair (inner.eval Common.model (decode 1 γ)) (evalRows f.2 w)) res := by
      rw [sameLocal]
      exact le_trans _ (resPair l r) _ (resPair_mono fromLocal after) bound
    exact ⟨γ,le_trans _ (fnValue f res rowEmpty) _
      ((arrow_le _ _ _ _ _ _).mpr ⟨shared,smaller,Common.rowLe_refl _⟩) seen⟩
  · rintro ⟨γ,seen⟩
    let r := γ (.site 2)
    let e := (γ .argument).2
    let f := shell r e
    let localResult := inner.eval Common.model (decode 1 γ)
    have caller : Typing (scopes := 1) [] [.mono f] (.app (.var 0) (.lit .unit)) (evalRows e r) :=
      (exact_call_shape (fun _ => mono_var (i := 0) (v := f) rfl)
        (fun o => Typing.lit_iff _ _ _ o) _).mpr
        ⟨r,(conjunction_is_lower_for_all _ _).mp (Common.subtype_refl _) _ List.mem_cons_self,comp_refl _⟩
    have received := (returning_lambda_code [.mono f] localResult).mpr ⟨γ,comp_refl _⟩
    exact ⟨f,resPair localResult (evalRows e r),.pair received caller (comp_refl _),seen⟩

theorem escaping_checked_total :
    ∃ res : Readback (Port 1),
      correlatedDisplay (Program.ground (n := 1) escapingReturning) = some res ∧
      ∀ out, Declarative escapingReturning out ↔ ∃ γ, res.Up 1 γ out := by
  have ran : ∃ rd, checked [] escapingCode = some rd := ⟨_,rfl⟩
  obtain ⟨rd,checkedOut⟩ := ran
  refine ⟨rd,by simp [correlatedDisplay,escaping_actual_draft,checkedOut],fun out => ?_⟩
  have comp := (checked_contract _ _ _ checkedOut).2.2
  exact (escaping_source_all_types out).trans (exists_congr fun γ => by
    rw [comp,escaping_code_eval])

end Yulang.I146.C699.Local
