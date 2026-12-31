import Yulang.DemandPortEnv

/-!
# Calls through local symbolic entries

A known arrow fixes the argument demand, including its row. The result
pays the cost of obtaining the arrow as well as its latent effects.
Reading a continuation is pure, so a resumption retains the action's
symbolic result unchanged.
-/
namespace Yulang.Demand.Interface

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {ι K Op : Type} {d i : Nat}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M
local notation "F" => Form ι d K

def Local.call [DecidableEq K] [DecidableEq ι] : Local ι d K → F → Option F
  | .resume a result, arg => some ⟨result, .conj arg.guard (arg.port.test a)⟩
  | .data ⟨.known (.arrow t r u f), fx⟩, arg =>
    some ⟨⟨.known u, fx.combine (.known f)⟩, .conj arg.guard (arg.port.test (t, r))⟩
  | _, _ => none

variable [DecidableEq K] {s : Op → Signature (model d K) K}
  {Γ : List (Binding (model d K) Op K (Fin d))} {x : Expr Op K (Fin d)}
  {a b c : Comp (model d K)}

theorem mono_iff (get : Γ[i]? = some (.mono a)) :
    Typing M V s Γ (.var i) c ↔ Comp.le M a c := by
  constructor
  · intro h
    obtain ⟨w, found, ok⟩ := (Typing.var_iff ..).mp h
    rw [get] at found
    cases found
    exact (BindingTyping.mono_iff ..).mp ok
  · exact fun h => .var get (.mono h)

private theorem call_iff {r : Directed.Row d K}
    (get : Γ[i]? = some (.mono (Comp.arrow M a b, r))) :
    Typing M V s Γ (.app (.var i) x) c ↔
      Typing M V s Γ x a ∧ Subtype b.1 c.1 ∧ RowLe r c.2 ∧ RowLe b.2 c.2 := by
  rw [app_iff]
  constructor
  · rintro ⟨u, hf, hx⟩
    obtain ⟨arrow, row⟩ := (mono_iff get).mp hf
    obtain ⟨dom, cod⟩ := arrowBounds (p := a) (q := b) (a := u) (b := c) arrow
    exact ⟨widen hx dom, cod.1, row, cod.2⟩
  · rintro ⟨hx, ty, eval, latent⟩
    exact ⟨a, (mono_iff get).mpr ⟨.arrow (.refl _) (row_refl _) ty latent, eval⟩, hx⟩

theorem Local.call_exact [DecidableEq ι] {v : ι → C} {w : Local ι d K} {p q : F}
    (get : Γ[i]? = some (.mono (w.read v))) (hx : Exact s Γ v x p)
    (hit : w.call p = some q) : Exact s Γ v (.app (.var i) x) q := by
  unfold Local.call at hit
  split at hit <;> try contradiction
  · rename_i a result
    cases hit
    intro c
    change Typing M V s Γ (.app (.var i) x) c ↔
      (p.guard.conj (p.port.test a)).Holds (Test.Holds v) ∧ Comp.le M (result.read v) c
    rw [call_iff (a := a) (b := result.read v) (r := []) get, hx,
      Circuit.conj_iff, Port.test_iff, and_iff_right (row_bottom c.2)]
    rfl
  · rename_i t r u f fx
    cases hit
    intro c
    change Typing M V s Γ (.app (.var i) x) c ↔
      (p.guard.conj (p.port.test (t,r))).Holds (Test.Holds v) ∧
        Subtype u c.1 ∧ RowLe ((fx.combine (.known f)).read v) c.2
    rw [call_iff (a := (t,r)) (b := (u,f)) (r := fx.read v) get, hx,
      Circuit.conj_iff, Port.test_iff]
    exact and_congr Iff.rfl (and_congr Iff.rfl (Footprint.combine_iff v fx (.known f) c.2).symm)

end Yulang.Demand.Interface
