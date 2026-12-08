import Yulang.I146LexicalSourceAgreementC699

/-! An existence-only checker for a closed lambda. Its witness is built
inside the checker. It is never the public principal type of that lambda
or a guessed typing for a variable in the surrounding source. -/
namespace Yulang.I146.C699.Local.Lexical

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation Declarations)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared (decode)
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code compile joined data)
open Yulang.I146.C699.Local.GroundScope
open Yulang.I144.C690.LetComposition (Minimum)
open Yulang.I145.C697.Emitter (eqTy_sound)
open Yulang.I145.C697.Emitter.Data (pair_minimum)
open Yulang.I143.C679.LetEta (comp_refl)
open Common (rowJoin rowEmpty)
open Yulang.CommonEffectTypeNormalisation (bottom_subtype)

def probe (table : Declarations Empty) (env : List (Code n)) (cut : Nat) :
    Resolved s → Option (Code n)
  | .app f x => do
    let left ← probe table env cut f
    let _right ← probe table env cut x
    match left.ty with
    | .bottom => some ⟨.bottom,left.row⟩
    | _ => (compile table env (.app f x) cut).map Prod.fst
  | .pair a b => do
    let x ← probe table env cut a
    let y ← probe table env cut b
    return data .pair x y
  | t => (compile table env t cut).map Prod.fst

theorem bottom_callee_min {S : List CommonEffectRecursiveSource.SemanticSignature}
    {Γ : List (CommonEffectRecursiveSource.Binding s)} {a b : CommonEffectRecursiveSource.Expr s}
    (row : Common.Row) (x : Computation) (f : Minimum S Γ a (.bottom,row))
    (g : Minimum S Γ b x) : Minimum S Γ (.app a b) (.bottom,row) := by
  intro out
  rw [Typing.app_iff]
  constructor
  · rintro ⟨domain,result,immediate,h,_,upper⟩
    have floor := (f _).mp h
    exact ⟨bottom_subtype _,fun j present => upper.2 j (.inl (floor.2 j present))⟩
  · intro le
    refine ⟨x,(.bottom,rowEmpty),row,(f _).mpr ⟨bottom_subtype _,Common.rowLe_refl _⟩,
      (g _).mpr (comp_refl _),le.1,?_⟩
    intro j h
    exact h.elim (le.2 j) False.elim

theorem head_projection_models (table : Declarations Empty) (env : List (Code n)) (cut : Nat)
    (t : Resolved s) (d : Code n)
    (safe : Env cut env) (r : (compile table env t cut).map Prod.fst = some d) (γ : Port n → Computation) :
    Minimum (signatures table) (arity s γ env) t.embed (valCode s γ d) := by
  cases ran : compile table env t cut with
  | none => simp [ran] at r
  | some found =>
    obtain ⟨result,next⟩ := found
    simp [ran] at r
    subst result
    exact successful_ground_walk_all_models table t env cut next d safe ran γ

theorem witness_probe_models (table : Declarations Empty) (env : List (Code n)) (cut : Nat)
    (t : Resolved s) (d : Code n) (safe : Env cut env) (r : probe table env cut t = some d)
    (γ : Port n → Computation) :
    Minimum (signatures table) (arity s γ env) t.embed (valCode s γ d) := by
  induction t generalizing d with
  | app f a hf ha =>
    simp only [probe,bind,Option.bind_eq_some_iff] at r
    obtain ⟨left,x,right,y,done⟩ := r
    split at done
    · rename_i shape
      obtain rfl := Option.some.inj done.symm
      have fn := hf _ x
      have shapeValue : valCode s γ left = (.bottom,left.row.eval Common.model (decode s γ)) := by
        unfold valCode CompTerm.eval
        rw [shape]
        rfl
      rw [shapeValue] at fn
      exact bottom_callee_min _ _ fn (ha _ y)
    · exact head_projection_models _ _ _ _ _ safe done γ
  | pair a b ha hb =>
    simp only [probe,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at r
    obtain ⟨x,xa,y,yb,rfl⟩ := r
    intro out
    have m := pair_minimum _ _ _ _ _ _ (ha _ xa) (hb _ yb) out
    have meaning : valCode s γ (data .pair x y) =
      (Common.pair (valCode s γ x).1 (valCode s γ y).1,rowJoin (valCode s γ x).2 (valCode s γ y).2) :=
      Prod.ext rfl (ground_row_join s γ x.row y.row)
    change Typing _ _ (.pair a.embed b.embed) out ↔ Comp.le Common.model (valCode s γ (data .pair x y)) out
    rw [meaning]
    exact m
  | _ => exact head_projection_models _ _ _ _ _ safe r γ

def witnessClosed (table : Declarations Empty) : Resolved s → Bool
  | .lam body => (probe table ([.pure .bottom] : List (Code 0)) 0 body).isSome
  | _ => false

theorem imported_witness_is_value (table : Declarations Empty) (t : Resolved s)
    (positive : witnessClosed table t = true) : t.embed.isValue = true := by
  cases t <;> first | rfl | cases positive

theorem imported_witness_can_purify (table : Declarations Empty) (t : Resolved s)
    (positive : witnessClosed table t = true) (Γ : List (CommonEffectRecursiveSource.Binding s)) :
    Yulang.I144.C690.LetComposition.CanPurify (signatures table) Γ t.embed := by
  cases t with
  | lam body => exact Yulang.I144.C690.LetComposition.lambda_purifies _ _ _
  | _ => cases positive

theorem actual_closed_witness (table : Declarations Empty) (t : Resolved s) (ok : witnessClosed table t = true)
    (Γ : List (CommonEffectRecursiveSource.Binding s)) :
    ∃ c : Common.Ty, Typing (signatures table) Γ t.embed (Comp.pure Common.model c) := by
  cases t with
  | lam body =>
    have existsBody : ∃ code, probe table ([.pure .bottom] : List (Code 0)) 0 body = some code :=
      Option.isSome_iff_exists.mp ok
    obtain ⟨code,got⟩ := existsBody
    let γ : Port 0 → Computation := fun _ => (.bottom,rowEmpty)
    have safe : Env 0 ([.pure .bottom] : List (Code 0)) :=
      env_cons (code_pure (exact_nil _)) (fun _ no => by cases no)
    let a : Computation := (.bottom,rowEmpty)
    let b := valCode s γ code
    have bodyTyped : Typing (signatures table) [.mono a] body.embed b :=
      (witness_probe_models table _ _ _ _ safe got γ _).mpr (comp_refl _)
    have enlarged := adding_unobserved_suffix _ body [.mono a] Γ b bodyTyped
    exact ⟨Comp.arrow Common.model a b,.lam enlarged (comp_refl _)⟩
  | _ => cases ok

end Yulang.I146.C699.Local.Lexical
