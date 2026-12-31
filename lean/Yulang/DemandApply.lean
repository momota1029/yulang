import Yulang.DemandResult

/-!
# Eliminating the argument witness at a direct lambda application

A path through the body fixes a list of demands on the computation
argument, including its effects. With at least one demand the intersection
of the rows can be represented by filtering the first finite row. Without
one, the argument must still be typable, so a choice remains.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

private def effects (x : C) : Directed.Row d K := x.2

private def common (r : Directed.Row d K) (ds : List C) : Directed.Row d K :=
  r.filter fun o => ds.all fun x => decide (o ∈ effects x)

private theorem common_mem (r : Directed.Row d K) (ds : List C) (o : Directed.Occurrence d K) :
    o ∈ common r ds ↔ o ∈ r ∧ ∀ x ∈ ds, o ∈ effects x := by
  simp [common]

def lower : List C → Option C
  | [] => none
  | [x] => some x
  | x :: y :: ds => some (meet ((x :: y :: ds).map Prod.fst), common x.2 (y :: ds))

theorem lower_exact (ds : List C) (a : C) :
    (∀ x ∈ ds, Comp.le M a x) ↔
    match lower ds with | some b => Comp.le M a b | none => True := by
  match ds with
  | [] => simp [lower]
  | [x] => simp [lower]
  | x :: y :: ds =>
    change _ ↔ Subtype a.1 (meet ((x :: y :: ds).map Prod.fst)) ∧
      RowLe a.2 (common x.2 (y :: ds))
    erw [le_meet]
    erw [List.forall_mem_map]
    constructor
    · intro h
      refine ⟨fun z hz => (h z hz).1, fun o ho => (common_mem _ _ _).mpr ?_⟩
      exact ⟨(h x List.mem_cons_self).2 o ho,
        fun z hz => (h z (List.mem_cons_of_mem _ hz)).2 o ho⟩
    · rintro ⟨ht, hr⟩ z hz
      refine ⟨ht z hz, fun o ho => ?_⟩
      obtain ⟨first, rest⟩ := (common_mem _ _ _).mp (hr o ho)
      rcases List.mem_cons.mp hz with rfl | mem
      · exact first
      · exact rest z mem

def applyBody (body : Query C) (arg : C → Query C) : Query C :=
  plug body fun ds =>
    match lower ds with
    | some a => arg a
    | none => pick arg

variable {s : Op → Signature (model d K) K}
  {Γ : List (Binding (model d K) Op K (Fin d))}
  {e x : Expr Op K (Fin d)} {c : Comp (model d K)}
  {body : Query (Comp (model d K))} {arg : Comp (model d K) → Query (Comp (model d K))}

theorem sat_applyBody
    (he : ∀ a, Sat (BindingLookup M V s (.mono a :: Γ)) body ↔ Typing M V s (.mono a :: Γ) e c)
    (hx : ∀ a, Sat (BindingLookup M V s Γ) (arg a) ↔ Typing M V s Γ x a) :
    Sat (BindingLookup M V s Γ) (applyBody body arg) ↔ Typing M V s Γ (.app (.lam e) x) c := by
  have lam (a : C) :
      Typing M V s Γ (.lam e) (Comp.arrow M a c, c.2) ↔
      Sat (BindingLookup M V s (.mono a :: Γ)) body := by
    rw [he]
    apply direct_lam
    intro p q le h
    exact (he p).mp (narrow_close le ((he q).mpr h))
  have choose (ds : List C) :
      Sat (BindingLookup M V s Γ)
        (match lower ds with | some b => arg b | none => pick arg) ↔
      ∃ a, (∀ z ∈ ds, Comp.le M a z) ∧ Typing M V s Γ x a := by
    simp only [lower_exact]
    cases lower ds with
    | none => simp only [sat_pick, hx, true_and]
    | some b =>
      rw [hx]
      exact ⟨fun h => ⟨b, ⟨.refl _, row_refl _⟩, h⟩, fun ⟨_, le, h⟩ => widen h le⟩
  rw [applyBody, sat_plug, app_iff]
  simp only [choose, lam, lookup_push, sat_push, BindingTyping.mono_iff]
  constructor
  · rintro ⟨t, ht, hΓ, a, ha, h⟩
    exact ⟨a, ⟨t, ht, hΓ, ha⟩, h⟩
  · rintro ⟨a, ⟨t, ht, hΓ, ha⟩, h⟩
    exact ⟨t, ht, hΓ, a, ha, h⟩

end Yulang.Demand
