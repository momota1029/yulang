import Yulang.I146NestedRelocationSourceC700

/-! Actual readback of the formerly unresolved nested capture,
with every declarative model in both directions. The theorem is
about this resolved AST and the ordinary typing rules. -/
namespace Yulang.I146.C700.Relocation.Nested

open Core.PresenceGeneration (Comp TyTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I142.C677 (Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft CallArrows conjunction finite_local_call_saturation)
open Yulang.I146.C700.ProductCapture (nestedNegative productDisplay)
open Yulang.I146.C699.Local (u resPair resPair_mono)
open Yulang.I146.C699.Local.Seed.Transport (clamp)
open Yulang.I145.C697.Arrow (fnValue evalRows arrow_le)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (comp_refl)
open Common (rowEmpty)

structure Shape where
  raw : Computation
  one : Computation
  nestedResult : Computation
  nestedRow : Common.Row
  fromCapture : Computation
  outside : Computation

def arg (a : Shape) : Computation := thunk (clamp a.raw [(u,a.one)]) a.nestedResult a.nestedRow
def requirements (a : Shape) := [(arg a,a.fromCapture),(u,a.outside)]
def result (w : Shape) (e : Common.Row) :=
  resPair (kept w.raw w.one w.fromCapture e) (evalRows e w.outside)
def model (w : Shape) (e : Common.Row) :=
  fnValue (conjunction (CallArrows (requirements w)),e) (result w e) rowEmpty

theorem outer_obligations (f out : Computation) :
    Typing (scopes := 1) [] [.mono f]
      (.pair (.lam (.pair (.app (.var 0) (.lit .unit))
        (.app (.var 1) (.lam (.app (.var 0) (.var 1)))))) (.app (.var 0) (.lit .unit))) out ↔
    ∃ w, (∀ ty ∈ CallArrows (requirements w), Common.Subtype f.1 ty) ∧
      Comp.le Common.model (result w f.2) out := by
  rw [Typing.pair_iff]
  constructor
  · rintro ⟨l,r,a,b,up⟩
    obtain ⟨raw,p,c,e,q,hit,left⟩ := (captured_lambda_models f l).mp a
    obtain ⟨t,rightCall,right⟩ := (exact_call_shape
      (fun _ => mono_var (v := f) (i := 0) rfl) (fun o => Typing.lit_iff _ _ _ o) r).mp b
    refine ⟨⟨raw,p,c,e,q,t⟩,?_,le_trans _ _ _ (resPair_mono left right) up⟩
    intro ty seen
    rcases List.mem_cons.mp seen with now|later
    · exact now.symm ▸ hit
    · exact (List.mem_singleton.mp later).symm ▸ rightCall
  · rintro ⟨w,ready,up⟩
    refine ⟨kept w.raw w.one w.fromCapture f.2,evalRows f.2 w.outside,?_,?_,up⟩
    · exact (captured_lambda_models f _).mpr ⟨w.raw,w.one,w.nestedResult,w.nestedRow,w.fromCapture,
        ready _ List.mem_cons_self,comp_refl _⟩
    · exact (exact_call_shape (fun _ => mono_var (v := f) (i := 0) rfl) (fun o => Typing.lit_iff _ _ _ o) _).mpr
        ⟨w.outside,ready _ (List.mem_cons_of_mem _ List.mem_cons_self),comp_refl _⟩

theorem nested_actual_source_exact (out : Computation) :
    Declarative nestedNegative out ↔ ∃ w e, Comp.le Common.model (model w e) out := by
  change Typing [] [] (.lam
    (.pair (.lam (.pair (.app (.var 0) (.lit .unit))
      (.app (.var 1) (.lam (.app (.var 0) (.var 1)))))) (.app (.var 0) (.lit .unit)))) out ↔ _
  rw [Typing.lam_iff]
  refine Iff.trans (b := (∃ w f, (∀ ty ∈ CallArrows (requirements w), Common.Subtype f.1 ty) ∧
    Comp.le Common.model (fnValue f (result w f.2) rowEmpty) out)) ?_
    (finite_local_call_saturation requirements result out)
  constructor
  · rintro ⟨f,b,expr,up⟩
    obtain ⟨w,read,min⟩ := (outer_obligations f b).mp expr
    exact ⟨w,f,read,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
      ⟨comp_refl _,min,Common.rowLe_refl _⟩) up⟩
  · rintro ⟨w,f,read,up⟩
    exact ⟨f,result w f.2,(outer_obligations f _).mpr ⟨w,read,comp_refl _⟩,up⟩

def generatedCode : Draft 1 :=
  let root : Name (Port 1) := .param .argument
  let raw : Name (Port 1) := .param (.site 0)
  let p : Name (Port 1) := .param (.site 1)
  let e : Name (Port 1) := .param (.site 2)
  let c : Name (Port 1) := .param (.site 3)
  let q : Name (Port 1) := .param (.site 4)
  let t : Name (Port 1) := .param (.site 5)
  let use : TyTerm (Name (Port 1)) := .arrow (.base .unit) .empty (.var p) (.var p)
  let shape := TyTerm.inter (.var raw) (.inter use .top)
  let need := TyTerm.arrow shape (.var raw) (.var c) (.var c)
  let nested := TyTerm.arrow (.inter need .top) (.var e) (.var c) (.join (.var e) (.var c))
  let outer₁ := TyTerm.arrow nested .empty (.var q) (.var q)
  let outer₂ := TyTerm.arrow (.base .unit) .empty (.var t) (.var t)
  let kept := TyTerm.arrow shape (.var raw) (.pair (.var p) (.var q))
    (.join (.join (.var raw) (.var p)) (.join (.var root) (.var q)))
  ⟨[],.pure (.arrow (.inter outer₁ (.inter outer₂ .top)) (.var root)
    (.pair kept (.var t)) (.join (.var root) (.var t)))⟩

def received (ρ : Port 1 → Computation) : Shape :=
  ⟨ρ (.site 0),ρ (.site 1),ρ (.site 3),(ρ (.site 2)).2,ρ (.site 4),ρ (.site 5)⟩

theorem produced_from_actual_nested_term :
    trialDraft (Program.ground (n := 1) nestedNegative) = some generatedCode := rfl

theorem generated_exact (ρ : Port 1 → Computation) :
    generatedCode.code.eval Common.model (decode 1 ρ) =
      model (received ρ) (ρ .argument).2 := by
  unfold model received result kept innerResult
    Yulang.I146.C699.Local.resPair Yulang.I145.C697.Arrow.fnValue Yulang.I145.C697.Arrow.evalRows
  simp only [Yulang.I145.C697.Emitter.join_empty_left]
  rfl

theorem checked_relocation_on_actual_nested_source :
    ∃ r : Readback (Port 1), trialDisplay (Program.ground (n := 1) nestedNegative) = some r ∧
      ∀ out, Declarative nestedNegative out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,shown⟩ : ∃ r, checked generatedCode.allowed generatedCode.code = some r := ⟨_,rfl⟩
  have seen := (checked_contract _ _ _ shown).2.2
  refine ⟨r,by simp [trialDisplay,produced_from_actual_nested_term,shown],fun out => ?_⟩
  refine (nested_actual_source_exact out).trans ?_
  constructor
  · rintro ⟨w,e,h⟩
    let ρ : Port 1 → Computation := fun
      | .argument => (.bottom,e)
      | .site 0 => w.raw
      | .site 1 => w.one
      | .site 2 => (.bottom,w.nestedRow)
      | .site 3 => w.nestedResult
      | .site 4 => w.fromCapture
      | .site 5 => w.outside
      | _ => u
    exact ⟨ρ,(seen 1 ρ out).mpr ((generated_exact ρ).symm ▸ h)⟩
  · rintro ⟨ρ,h⟩
    exact ⟨received ρ,(ρ .argument).2,generated_exact ρ ▸ (seen _ _ _).mp h⟩

end Yulang.I146.C700.Relocation.Nested
