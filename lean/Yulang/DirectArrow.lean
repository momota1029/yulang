import Yulang.StructuralForced
import Yulang.DemandWiden

/-!
# Eliminating the private outer value port of an opened arrow

The root is fresh (`none`). The two children and all row identifiers already
exist and can be aliased. The retained relation can constrain them arbitrarily.
In particular, opening a scheme still chooses fresh instantiations on each use.
The only extra equation is the definition of the root itself.
-/

namespace Yulang.UnifiedInference.DirectArrow

open Inference (Model Comp)

variable {ι : Type u} {κ : Type v}

structure Ports (ι : Type u) (κ : Type v) where
  input : ι
  output : ι
  latent : κ

def restrict {α : Type w} (u : Option ι → α) : ι → α := fun i => u (some i)

section Extension

variable (M : Model) (a : Ports ι κ) (e : M.Row)
  (R : (ι → M.Ty) → (κ → M.Row) → Prop)

/-- The formal input row is supplied separately, e.g. empty for a checked value. -/
def root (v : ι → M.Ty) (r : κ → M.Row) : M.Ty :=
  M.arrow (v a.input) e (v a.output) (r a.latent)

def extend (v : ι → M.Ty) (r : κ → M.Row) : Option ι → M.Ty
  | none => root M a e v r
  | some i => v i

def Expanded (u : Option ι → M.Ty) (r : κ → M.Row) : Prop :=
  R (restrict u) r ∧ u none = root M a e (restrict u) r

@[simp] theorem restrict_extend (v : ι → M.Ty) (r : κ → M.Row) :
    restrict (extend M a e v r) = v := rfl

theorem extend_restrict {u : Option ι → M.Ty} {r : κ → M.Row}
    (h : Expanded M a e R u r) : extend M a e (restrict u) r = u := by
  funext i
  cases i with
  | none => exact h.2.symm
  | some => rfl

theorem extend_iff (v : ι → M.Ty) (r : κ → M.Row) :
    Expanded M a e R (extend M a e v r) r ↔ R v r :=
  ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

/-- Exact projection for each old assignment, including all correlations among
retained ports. No bounds, graph reachability or disjointness of children needed. -/
theorem project_iff (v : ι → M.Ty) (r : κ → M.Row) :
    (∃ u, restrict u = v ∧ Expanded M a e R u r) ↔ R v r := by
  constructor
  · rintro ⟨u, rfl, h⟩
    exact h.1
  · exact fun h => ⟨extend M a e v r, rfl, (extend_iff M a e R v r).mpr h⟩

/-- The only consumer of the root can be inlined. Rows remain unchanged. -/
theorem consume_iff (r : κ → M.Row) (use : (ι → M.Ty) → M.Ty → Prop) :
    (∃ u, Expanded M a e R u r ∧ use (restrict u) (u none)) ↔
      ∃ v, R v r ∧ use v (root M a e v r) := by
  constructor
  · rintro ⟨u, h, hu⟩
    rw [h.2] at hu
    exact ⟨restrict u, h.1, hu⟩
  · rintro ⟨v, h, hv⟩
    exact ⟨extend M a e v r, (extend_iff M a e R v r).mpr h, hv⟩

end Extension

open SignedStructural

variable {d : Nat} {K : Type}
local notation "M" => model d K
local notation "T" => Ty d K
local notation "F" => Directed.Row d K
local notation "C" => Comp M

/-- An arrow demand reverses both orders on the argument. -/
theorem demand_iff (a : Ports ι κ) (e : F) (v : ι → T) (r : κ → F) (x c : C) :
    Subtype (root M a e v r) (Comp.arrow M x c) ↔
      Comp.le M x (v a.input, e) ∧ Comp.le M (v a.output, r a.latent) c := by
  refine Iff.trans (StructuralDecisions.arrow_forced
    (v a.input) (v a.output) x.1 c.1 e (r a.latent) x.2 c.2) ?_
  exact ⟨fun ⟨i, o, x, y⟩ => ⟨⟨x, i⟩, y, o⟩, fun ⟨⟨x, i⟩, y, o⟩ => ⟨i, o, x, y⟩⟩

/-- A checked argument already denotes a value. Returning the output port itself
leaves just the checked-to-input value edge and latent-to-current row edge.
Any extra routing for the argument computation stays in R. -/
theorem emit_iff (a : Ports ι κ) (e : F) (R : (ι → T) → (κ → F) → Prop)
    (v : ι → T) (r : κ → F) (checked : ι) (now : κ) :
    (∃ u, restrict u = v ∧ Expanded M a e R u r ∧
      Subtype (u none) (.arrow (u (some checked)) [] (u (some a.output)) (r now))) ↔
    R v r ∧ Subtype (v checked) (v a.input) ∧ RowLe (r a.latent) (r now) := by
  have edges := demand_iff a e v r (v checked, []) (v a.output, r now)
  constructor
  · rintro ⟨u, hv, h, use⟩
    subst v
    rw [h.2] at use
    obtain ⟨input, output⟩ := edges.mp use
    exact ⟨h.1, input.1, output.2⟩
  · rintro ⟨h, input, latent⟩
    exact ⟨extend M a e v r, rfl, (extend_iff M a e R v r).mpr h,
      edges.mpr ⟨⟨input, row_bottom _⟩, .refl _, latent⟩⟩

open RecursiveEffects

/-- A function may have many openings. Each application selects its own witnesses.
The hypothesis specifies exactly the typings of the function at arrow demands.
The conclusion uses the original argument judgment and the retained ports only. -/
theorem app_iff [DecidableEq K] {Op : Type} {s : Op → Signature M K}
    {Γ : List (Binding M Op K (Fin d))} {f x : Expr Op K (Fin d)}
    (a : Ports ι κ) (R : F → F → (ι → T) → (κ → F) → Prop) (c : C)
    (hf : ∀ y : C, Typing M (rowView d K) s Γ f (Comp.arrow M y c, c.2) ↔
      ∃ e ef r u, Expanded M a e (R e ef) u r ∧
        Comp.le M (u none, ef) (Comp.arrow M y c, c.2)) :
    Typing M (rowView d K) s Γ (.app f x) c ↔
      ∃ e ef r v, R e ef v r ∧ Typing M (rowView d K) s Γ x (v a.input, e) ∧
        Comp.le M (v a.output, r a.latent) c ∧ RowLe ef c.2 := by
  rw [Demand.app_iff]
  constructor
  · rintro ⟨y, h, hx⟩
    obtain ⟨e, ef, r, u, h, sub, eval⟩ := (hf y).mp h
    change Subtype (u none) (Comp.arrow M y c) at sub
    rw [h.2] at sub
    obtain ⟨input, output⟩ := (demand_iff a e (restrict u) r y c).mp sub
    exact ⟨e, ef, r, restrict u, h.1, Demand.widen hx input, output, eval⟩
  · rintro ⟨e, ef, r, v, h, hx, output, eval⟩
    refine ⟨(v a.input, e), (hf _).mpr ⟨e, ef, r, extend M a e v r,
      (extend_iff M a e (R e ef) v r).mpr h, ?_, eval⟩, hx⟩
    exact (demand_iff a e v r (v a.input, e) c).mpr ⟨⟨.refl _, row_refl _⟩, output⟩

/-- Concrete instance for the existing signature rule. The choice of value
types is local to the application. All row assignments stay captured. -/
theorem signature_app_iff [DecidableEq K] {Op : Type} {s : Op → Signature M K}
    {Γ : List (Binding M Op K (Fin d))} {x : Expr Op K (Fin d)} {i n : Nat}
    (a : Ports ι κ) (e ef : F) (v : (Fin n → T) → ι → T) (r : κ → F) (c : C)
    (get : Γ[i]? = some (.signature n (fun θ => (root M a e (v θ) r, ef)))) :
    Typing M (rowView d K) s Γ (.app (.var i) x) c ↔
      ∃ θ, Typing M (rowView d K) s Γ x (v θ a.input, e) ∧
        Comp.le M (v θ a.output, r a.latent) c ∧ RowLe ef c.2 := by
  let R := fun (i f : F) (w : ι → T) (z : κ → F) =>
    i = e ∧ f = ef ∧ z = r ∧ ∃ θ, w = v θ
  refine (app_iff a R c ?_).trans ?_
  · intro y
    rw [Typing.var_iff]
    constructor
    · rintro ⟨b, found, h⟩
      rw [get] at found
      cases found
      obtain ⟨θ, le⟩ := (BindingTyping.signature_iff ..).mp h
      exact ⟨e, ef, r, extend M a e (v θ) r,
        (extend_iff M a e (R e ef) (v θ) r).mpr ⟨rfl, rfl, rfl, θ, rfl⟩, le⟩
    · rintro ⟨p, f, z, u, ⟨⟨rfl, rfl, rfl, θ, hw⟩, h⟩, le⟩
      refine ⟨_, get, (BindingTyping.signature_iff ..).mpr ⟨θ, ?_⟩⟩
      rw [h, hw] at le
      exact le
  · constructor
    · rintro ⟨p, f, z, w, ⟨rfl, rfl, rfl, θ, rfl⟩, h⟩
      exact ⟨θ, h⟩
    · rintro ⟨θ, h⟩
      exact ⟨e, ef, r, v θ, ⟨rfl, rfl, rfl, θ, rfl⟩, h⟩

end Yulang.UnifiedInference.DirectArrow
