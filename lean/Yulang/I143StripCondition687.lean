import Yulang.I143SharedStrip687

namespace Yulang.I143.C687.StripCondition
open Common (Row rowLe rowJoin rowEmpty)
open CommonEffectRecursiveSource (Binding Expr Typing SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open SharedStrip (bool sig key strip2 strip least handler_minimum)
open C679.LetEta (comp_refl pure)
open C679.PurePairLet (mono_var)
open Core.PresenceGeneration (Comp)

def flagged (eta : Row) : Computation := (bool,eta)
def joins (A : Computation) (eta : Row) : Computation := (A.1,rowJoin eta A.2)

theorem branch_minimum {S : List SemanticSignature} {Γ : List (Binding s)} {c a : Nat}
    {A out : Computation} {eta : Row}
    (hf : Γ[c]? = some (.mono (flagged eta))) (ha : Γ[a]? = some (.mono A)) :
    Typing S Γ (.branch (.var c) (.var a) (.var a)) out ↔ Comp.le Common.model (joins A eta) out := by
  constructor
  · intro h
    cases h with
    | branch flag l r held =>
      rename_i _ L R
      have f := (mono_var hf).mp flag
      have base := (mono_var ha).mp l
      have joinOrder := (Common.common_union_is_join L.1 R.1 _).mp (Common.subtype_refl (.union L.1 R.1))
      exact ⟨Common.subtype_trans base.1 (Common.subtype_trans joinOrder.1 held.1),
        fun p group => group.elim (fun x => held.2 p (Or.inl (f.2 p x)))
          (fun x => held.2 p (Or.inr (Or.inl (base.2 p x))))⟩
  · intro h
    refine .branch (a := A) (b := A)
      (.var hf (.mono (comp_refl _))) (.var ha (.mono (comp_refl _))) (.var ha (.mono (comp_refl _))) ?_
    exact ⟨(Common.common_union_is_join _ _ _).mpr ⟨h.1,h.1⟩,
      fun p input => input.elim (fun c => h.2 p (Or.inl c))
        (fun rest => h.2 p (Or.inr (rest.elim id id)))⟩

def env (A : Computation) (eta : Row) : List (Binding 1) := [.mono (flagged eta),.mono A]

theorem strip2_minimum (A out : Computation) (eta : Row) :
    Typing [sig] (env A eta) strip2 out ↔ Comp.le Common.model (least (joins A eta)) out :=
  handler_minimum (env A eta) _ (joins A eta) out (fun _ => branch_minimum rfl rfl)

theorem strip_minimum (A out : Computation) (eta : Row) :
    Typing [sig] (env A eta) strip out ↔ Comp.le Common.model (least A) out :=
  handler_minimum (env A eta) _ A out (fun _ => mono_var (i := 1) rfl)

theorem unhandled_flag_survives (A out : Computation) (eta : Row) (p : Common.Occurrence)
    (extra : eta p) (different : p.1 ≠ key) (typed : Typing [sig] (env A eta) strip2 out) :
    out.2 p := by
  have known := (strip2_minimum A out eta).mp typed
  exact known.2 p ⟨Or.inl extra,fun capture => different (List.mem_singleton.mp capture.1)⟩

def externalFlag : Row := C680.FreeAxisFamily.row (key+1)
def data : Computation := pure (.base .unit)
def mark : Common.Occurrence := (key+1,[0])

theorem effectful_condition_separates :
    Typing [sig] (env data externalFlag) strip (least data) ∧
    ¬ Typing [sig] (env data externalFlag) strip2 (least data) := by
  refine ⟨(strip_minimum data (least data) externalFlag).mpr (comp_refl _),fun h => ?_⟩
  have land : externalFlag mark := ⟨Directed.raw (n := 1) (key+1),List.mem_cons_self,rfl⟩
  have notHandled : mark.1 ≠ key := by decide
  have combined := unhandled_flag_survives _ _ _ mark land notHandled h
  exact combined.1

end Yulang.I143.C687.StripCondition
