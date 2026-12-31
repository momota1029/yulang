import Yulang.DemandForm
import Yulang.DemandAtMin

/-! # Composition of conditional principal computations -/
namespace Yulang.Demand.Interface

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {ι K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "A" => RowInference.signedAlgebra d K
local notation "C" => Comp M
local notation "E" => Expr Op K (Fin d)
local notation "P" => Port ι d K
local notation "F" => Form ι d K

variable [DecidableEq ι]

def Output.merge : Output ι d K → Output ι d K → Output ι d K
  | .slot i, .slot j => if i = j then .slot i else .join (.slot i) (.slot j)
  | x, y => .join x y

theorem Output.merge_iff (v : ι → C) (x y : Output ι d K) (t : Ty d K) :
    Subtype ((x.merge y).read v) t ↔ Subtype (x.read v) t ∧ Subtype (y.read v) t := by
  unfold merge
  split
  · split
    · subst_vars
      simp
    · exact StructuralBase.union_is_join ..
  · exact StructuralBase.union_is_join ..

variable [DecidableEq K]
variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {v : ι → Comp (model d K)} {p q g : Form ι d K} {x y z : Expr Op K (Fin d)}
  {i l : Nat} {op : Op} {b : RowInference.Boundary K (Fin d)}

namespace Form

def pure (t : Ty d K) : F := ⟨⟨.known t, .known []⟩, .yes⟩

def together (p q : F) (out : Output ι d K) : F :=
  ⟨⟨out, p.port.fx.combine q.port.fx⟩, .conj p.guard q.guard⟩

def tag (l : Nat) (p : F) : F := ⟨⟨.tag l p.port.out, p.port.fx⟩, p.guard⟩

def wrap (b : RowInference.Boundary K (Fin d)) (p : F) : F :=
  ⟨⟨p.port.out, .wrap b p.port.fx⟩, p.guard⟩

def request (sig : Signature M K) (p : F) : F :=
  ⟨⟨.known sig.output, p.port.fx.combine (.known ((A).join ((A).head sig.key)
    (RowInference.keysRow A sig.extra)))⟩, .conj p.guard (p.port.out.test sig.input)⟩

def branch (g p q : F) : F :=
  ⟨⟨p.port.out.merge q.port.out, g.port.fx.combine (p.port.fx.combine q.port.fx)⟩,
    .conj (.conj g.guard (g.port.out.test (.base .bool))) (.conj p.guard q.guard)⟩

def beta (p q : F) : F := ⟨q.port, .conj p.guard q.guard⟩

def handler (k : K) (g p q : F) : F :=
  ⟨⟨p.port.out.merge q.port.out, (Footprint.mask k g.port.fx).combine
    (p.port.fx.combine q.port.fx)⟩, .conj g.guard (.conj p.guard q.guard)⟩

end Form

omit [DecidableEq ι] in
theorem le_iff (v : ι → C) (p : P) (c : C) :
    Comp.le M (p.read v) c ↔ Subtype (p.out.read v) c.1 ∧ RowLe (p.fx.read v) c.2 :=
  Iff.rfl

namespace Exact

-- Keep projections at the carrier types used by the typing judgment.
private theorem rows (p q : Footprint ι d K) (r : (M).Row) :
    RowLe ((p.combine q).read v) r ↔ RowLe (p.read v) r ∧ RowLe (q.read v) r :=
  Footprint.combine_iff v p q r

omit [DecidableEq K] in
private theorem values (p q : Output ι d K) (t : (M).Ty) :
    Subtype ((p.merge q).read v) t ↔ Subtype (p.read v) t ∧ Subtype (q.read v) t :=
  Output.merge_iff v p q t


theorem pair (hx : Exact s Γ v x p) (hy : Exact s Γ v y q) :
    Exact s Γ v (.pair x y) (p.together q (.pair p.port.out q.port.out)) := by
  intro c
  rw [pair_iff]
  simp only [hx _, hy _, Form.together, le_iff, Circuit.conj_iff, Output.read, rows]
  constructor
  · rintro ⟨a, b, ⟨gx, tx, rx⟩, ⟨gy, ty, ry⟩, sub⟩
    exact ⟨⟨gx, gy⟩, .trans (.pair tx ty) sub, rx, ry⟩
  · rintro ⟨⟨gx, gy⟩, sub, rx, ry⟩
    exact ⟨_, _, ⟨gx, .refl _, rx⟩, ⟨gy, .refl _, ry⟩, sub⟩

theorem fst (hx : Exact s Γ v x p) (hy : Exact s Γ v y q) :
    Exact s Γ v (.fst (.pair x y)) (p.together q p.port.out) := by
  intro c
  erw [fst_iff, direct_pair, hx, hy]
  simp only [Form.together, le_iff, Circuit.conj_iff, rows]
  exact ⟨fun ⟨⟨a,b,c⟩,d,_,e⟩ => ⟨⟨a,d⟩,b,c,e⟩, fun ⟨⟨a,d⟩,b,c,e⟩ => ⟨⟨a,b,c⟩,d,.top _,e⟩⟩

theorem snd (hx : Exact s Γ v x p) (hy : Exact s Γ v y q) :
    Exact s Γ v (.snd (.pair x y)) (p.together q q.port.out) := by
  intro c
  erw [snd_iff, direct_pair, hx, hy]
  simp only [Form.together, le_iff, Circuit.conj_iff, rows]
  exact ⟨fun ⟨⟨a,_,c⟩,d,b,e⟩ => ⟨⟨a,d⟩,b,c,e⟩, fun ⟨⟨a,d⟩,b,c,e⟩ => ⟨⟨a,.top _,c⟩,d,b,e⟩⟩

omit [DecidableEq ι] in
theorem tag (hx : Exact s Γ v x p) : Exact s Γ v (.variant l x) (p.tag l) := by
  intro c
  rw [variant_iff]
  simp only [hx _, Form.tag, le_iff, Output.read]
  exact ⟨fun ⟨_, ⟨ok, tx, row⟩, sub⟩ => ⟨ok, .trans (.variant tx) sub, row⟩,
    fun ⟨ok, sub, row⟩ => ⟨_, ⟨ok, .refl _, row⟩, sub⟩⟩

omit [DecidableEq ι] in
theorem wrap (hx : Exact s Γ v x p) : Exact s Γ v (.boundary b x) (p.wrap b) := by
  intro c
  rw [boundary_iff, hx]
  simp only [le_iff, Form.wrap, Footprint.read]
  exact and_congr Iff.rfl (and_congr Iff.rfl (Footprint.wrap_iff ..).symm)

theorem request (hx : Exact s Γ v x p) :
    Exact s Γ v (.request op x) (Form.request (s op) p) := by
  intro c
  rw [request_iff, hx]
  simp only [le_iff, Form.request, Output.read, rows, Footprint.read,
    Circuit.conj_iff]
  erw [Output.test_iff]
  grind only

theorem branch (hg : Exact s Γ v z g) (hx : Exact s Γ v x p) (hy : Exact s Γ v y q) :
    Exact s Γ v (.branch z x y) (g.branch p q) := by
  intro c
  rw [branch_iff, hg, hx, hy]
  simp only [Form.branch, le_iff, Circuit.conj_iff, Output.test_iff, rows,
    values]
  grind only

theorem letE (hx : Exact s Γ v x p)
    (hy : Exact s (.mono (p.port.clean.read v) :: Γ) v y q) :
    Exact s Γ v (.letE x y) (p.together q q.port.out) := by
  intro c
  rw [let_min hx]
  have used : Exact s (.mono (Comp.pure M (p.port.read v).1) :: Γ) v y q := hy
  rw [used]
  simp only [Form.together, le_iff, Circuit.conj_iff, rows]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨⟨a,c⟩,d,b,e⟩, fun ⟨⟨a,c⟩,d,b,e⟩ => ⟨a,b,c,d,e⟩⟩

omit [DecidableEq ι] in
theorem beta (hx : Exact s Γ v x p) (hy : Exact s (.mono (p.port.read v) :: Γ) v y q) :
    Exact s Γ v (.app (.lam y) x) (p.beta q) := by
  intro c
  rw [beta_min hx, hy, Form.beta, Circuit.conj_iff, and_assoc]

theorem handler (hg : Exact s Γ v z g)
    (hx : Exact s (.mono (g.port.clean.read v) :: Γ) v x p)
    (hy : Exact s (.mono (Comp.pure M (s op).input) ::
      .mono (Comp.pure M (Comp.arrow M (Comp.pure M (s op).output) (g.port.read v))) :: Γ) v y q) :
    Exact s Γ v (.handler op z x y) (Form.handler (s op).key g p q) := by
  intro c
  have ret : Exact s (.mono (Comp.pure M (g.port.read v).1) :: Γ) v x p := hx
  rw [handler_min hg, ret, hy]
  simp only [Form.handler, le_iff, Circuit.conj_iff, rows, Footprint.read,
    values]
  exact ⟨fun ⟨a,⟨b,u,r⟩,⟨e,t,f⟩,w⟩ => ⟨⟨a,b,e⟩,⟨u,t⟩,w,r,f⟩,
    fun ⟨⟨a,b,e⟩,⟨u,t⟩,w,r,f⟩ => ⟨a,⟨b,u,r⟩,⟨e,t,f⟩,w⟩⟩

end Exact
end Yulang.Demand.Interface
