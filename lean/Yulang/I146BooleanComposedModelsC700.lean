import Yulang.I146BooleanWalkScopeC700

/-! Reusable Boolean-demand transport on strict scalar constructors.
A result cannot be typed by discarding a required child or by forgetting
its lexical Boolean requirement. -/
namespace Yulang.I146.C700.BoolLedger

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation Declarations)
open CommonEffectRecursiveSource (Typing Expr Binding)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined)
open Yulang.I146.C699.Local.GroundScope
open Yulang.I144.C690.LetComposition (Minimum computed_let_minimum)
open Yulang.I144.C690.CaptureTransport (typing_refines Env)
open Yulang.I143.C679.LetEta (pure)

theorem minimum_given {table : Declarations Empty} {Γ : List (Code n)} {t : Resolved s}
    {x : Plan n} {ρ : Port n → Computation}
    (exactM : ExactModels table Γ t x ρ) (need : RootOK x.bool ρ) :
    Minimum (signatures table) (arity s ρ Γ) t.embed (valCode s ρ x.code) :=
  fun o => (exactM o).trans ⟨And.right,fun h => ⟨need,h⟩⟩

theorem unary_model {table : Declarations Empty} {Γ : List (Code n)} {t z : Resolved s}
    {x : Plan n} {ρ : Port n → Computation} {emitted : Code n}
    (child : ExactModels table Γ t x ρ)
    (has : ∀ o, Typing (signatures table) (arity s ρ Γ) z.embed o →
      ∃ a, Typing (signatures table) (arity s ρ Γ) t.embed a)
    (min : Minimum (signatures table) (arity s ρ Γ) t.embed (valCode s ρ x.code) →
      Minimum (signatures table) (arity s ρ Γ) z.embed (valCode s ρ emitted)) :
    ExactModels table Γ z (x.withCode emitted) ρ := by
  intro out
  constructor
  · intro h
    obtain ⟨a,observed⟩ := has out h
    have need := ((child a).mp observed).1
    exact ⟨need,(min (minimum_given child need) out).mp h⟩
  · rintro ⟨need,h⟩
    exact (min (minimum_given child need) out).mpr h

theorem binary_model {table : Declarations Empty} {Γ : List (Code n)} {a b t : Resolved s}
    {x y : Plan n} {ρ : Port n → Computation} {emitted : Code n}
    (left : ExactModels table Γ a x ρ) (right : ExactModels table Γ b y ρ)
    (has : ∀ out, Typing (signatures table) (arity s ρ Γ) t.embed out →
      (∃ l, Typing (signatures table) (arity s ρ Γ) a.embed l) ∧
      ∃ r, Typing (signatures table) (arity s ρ Γ) b.embed r)
    (model : Minimum (signatures table) (arity s ρ Γ) a.embed (valCode s ρ x.code) →
      Minimum (signatures table) (arity s ρ Γ) b.embed (valCode s ρ y.code) →
      Minimum (signatures table) (arity s ρ Γ) t.embed (valCode s ρ emitted)) :
    ExactModels table Γ t (x.both y emitted) ρ := by
  intro out
  constructor
  · intro h
    obtain ⟨⟨l,aSeen⟩,⟨r,bSeen⟩⟩ := has out h
    have L := ((left l).mp aSeen).1
    have R := ((right r).mp bSeen).1
    exact ⟨(root_or _ _ _).mpr ⟨L,R⟩,(model (minimum_given left L) (minimum_given right R) out).mp h⟩
  · rintro ⟨obligations,h⟩
    obtain ⟨L,R⟩ := (root_or _ _ _).mp obligations
    exact (model (minimum_given left L) (minimum_given right R) out).mpr h

theorem computed_let_model (table : Declarations Empty) (Γ : List (Code n))
    (a b : Resolved s) (x y : Plan n) (ρ : Port n → Computation)
    (ordinary : a.embed.isValue = false)
    (left : ExactModels table Γ a x ρ)
    (right : ExactModels table (.pure x.code.ty :: Γ) b y ρ) :
    ExactModels table Γ (.letE a b)
      (x.both y ⟨y.code.ty,joined x.code.row y.code.row⟩) ρ := by
  intro out
  have same : valCode s ρ ⟨y.code.ty,joined x.code.row y.code.row⟩ =
      ((valCode s ρ y.code).1,Common.rowJoin (valCode s ρ x.code).2 (valCode s ρ y.code).2) :=
    Prod.ext rfl (ground_row_join s ρ _ _)
  have exactLet (L : RootOK x.bool ρ) (R : RootOK y.bool ρ) :=
    computed_let_minimum (signatures table) (arity s ρ Γ) _ _ ordinary _ _
      (minimum_given left L) (minimum_given right R) out
  constructor
  · intro h
    obtain ⟨aOut,bOut,ta,tb,_⟩ := (Typing.letComputed_iff _ _ _ _ _ ordinary).mp h
    have did := (left aOut).mp ta
    have rhs : Typing (signatures table) (arity s ρ (.pure x.code.ty::Γ)) b.embed bOut :=
      typing_refines tb (.cons (.mono ⟨did.2.1,Common.rowEmpty_le _⟩) (Env.same _))
    have need := ((right bOut).mp rhs).1
    exact ⟨(root_or _ _ _).mpr ⟨did.1,need⟩,same.symm ▸ (exactLet did.1 need).mp h⟩
  · rintro ⟨f,r⟩
    obtain ⟨L,R⟩ := (root_or _ _ _).mp f
    exact (exactLet L R).mpr (same ▸ r)

end Yulang.I146.C700.BoolLedger
