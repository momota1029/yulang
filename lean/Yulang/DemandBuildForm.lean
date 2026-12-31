import Yulang.DemandFormRules
import Yulang.DemandCall

/-!
# One traversal of an open body, with no target computation

A binder can be referenced arbitrarily often. Only expose leaf ports
through such a binder, to avoid substituting a tree into itself at every
use. An opaque binder does not prevent compiling a body that ignores it.
-/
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

local notation "D" => Table ι d K

def Port.leaf (p : P) : Bool :=
  match p.out, p.fx with
  | .known _, .known _ | .slot _, .known _ | .known _, .slot _ | .slot _, .slot _ => true
  | _, _ => false

def Table.bind (tbl : D) (p : P) : D :=
  tbl.push (if p.leaf then some (.data p) else none)

def Table.arm (tbl : D) (sig : Signature M K) (p : P) : D :=
  let k := if p.leaf then some (.resume (Comp.pure M sig.output) p) else none
  (tbl.push k).push (some (.data (.constant (Comp.pure M sig.input))))

def Table.load (tbl : D) (i : Nat) : Option F :=
  match tbl.get i with
  | some (.data p) => some ⟨p, .yes⟩
  | _ => none

variable [DecidableEq K]
variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {v : ι → Comp (model d K)} {p q g : Form ι d K} {x y z : Expr Op K (Fin d)}
  {i l : Nat} {op : Op} {b : RowInference.Boundary K (Fin d)}

variable {tbl : Table ι d K}

theorem Table.Agrees.bind (h : Agrees v tbl Γ) (p : P) :
    Agrees v (tbl.bind p) (.mono (p.read v) :: Γ) := by
  apply h.push
  intro w found
  split at found <;> cases found
  rfl

theorem Table.Agrees.arm (h : Agrees v tbl Γ) (sig : Signature M K) (p : P) :
    Agrees v (tbl.arm sig p) (.mono (Comp.pure M sig.input) ::
      .mono (Comp.pure M (Comp.arrow M (Comp.pure M sig.output) (p.read v))) :: Γ) := by
  refine (h.push ?_).push ?_
  · intro w found
    split at found <;> cases found
    rfl
  · intro w found
    cases found
    rfl

theorem Table.Agrees.load (h : Agrees v tbl Γ) (hit : tbl.load i = some p) :
    Exact s Γ v (.var i) p := by
  unfold Table.load at hit
  split at hit <;> try contradiction
  rename_i a found
  cases hit
  intro c
  exact (mono_iff (h i _ found)).trans (and_iff_right trivial).symm

variable [DecidableEq ι]

def build (s : Op → Signature M K) : D → E → Option F
  | tbl, .var i => tbl.load i
  | _, .lit b => some (.pure (.base b))
  | _, .emptyRecord => some (.pure .emptyRecord)
  | tbl, .pair x y => do
    let p ← build s tbl x
    let q ← build s tbl y
    return p.together q (.pair p.port.out q.port.out)
  | tbl, .fst (.pair x y) => do
    let p ← build s tbl x
    let q ← build s tbl y
    return p.together q p.port.out
  | tbl, .snd (.pair x y) => do
    let p ← build s tbl x
    let q ← build s tbl y
    return p.together q q.port.out
  | tbl, .variant l x => do return (← build s tbl x).tag l
  | tbl, .request op x => do return Form.request (s op) (← build s tbl x)
  | tbl, .boundary b x => do return (← build s tbl x).wrap b
  | tbl, .branch g x y => do
    let r ← build s tbl g
    let p ← build s tbl x
    let q ← build s tbl y
    return r.branch p q
  | tbl, .letE x y => do
    let p ← build s tbl x
    let q ← build s (tbl.bind p.port.clean) y
    return p.together q q.port.out
  | tbl, .app (.lam y) x => do
    let p ← build s tbl x
    let q ← build s (tbl.bind p.port) y
    return p.beta q
  | tbl, .app (.var i) x => do
    let w ← tbl.get i
    w.call (← build s tbl x)
  | tbl, .handler op g x y => do
    let r ← build s tbl g
    let p ← build s (tbl.bind r.port.clean) x
    let q ← build s (tbl.arm (s op) r.port) y
    return Form.handler (s op).key r p q
  | _, _ => none

theorem build_exact (known : Table.Agrees v tbl Γ) (hit : build s tbl x = some p) :
    Exact s Γ v x p := by
  induction tbl, x using build.induct s generalizing p Γ with
  | case1 => exact known.load hit
  | case2 =>
    cases hit
    intro c
    exact (Typing.lit_iff ..).trans (and_iff_right trivial).symm
  | case3 =>
    cases hit
    intro c
    exact (Typing.emptyRecord_iff ..).trans (and_iff_right trivial).symm
  | case4 _ _ _ ix iy =>
    rw [build] at hit
    obtain ⟨_, hx, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact (ix known hx).pair (iy known hy)
  | case5 _ _ _ ix iy =>
    rw [build] at hit
    obtain ⟨_, hx, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact (ix known hx).fst (iy known hy)
  | case6 _ _ _ ix iy =>
    rw [build] at hit
    obtain ⟨_, hx, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact (ix known hx).snd (iy known hy)
  | case7 _ _ _ ix =>
    rw [build] at hit
    obtain ⟨_, hx, eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact (ix known hx).tag
  | case8 _ _ _ ix =>
    rw [build] at hit
    obtain ⟨_, hx, eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact (ix known hx).request
  | case9 _ _ _ ix =>
    rw [build] at hit
    obtain ⟨_, hx, eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact (ix known hx).wrap
  | case10 _ _ _ _ ig ix iy =>
    rw [build] at hit
    obtain ⟨_, hg, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, hx, next⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, hy, eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    exact (ig known hg).branch (ix known hx) (iy known hy)
  | case11 _ _ _ ix iy =>
    rw [build] at hit
    obtain ⟨a, hx, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact (ix known hx).letE (iy a (known.bind _) hy)
  | case12 _ _ _ ix iy =>
    rw [build] at hit
    obtain ⟨a, hx, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact (ix known hx).beta (iy a (known.bind _) hy)
  | case13 _ i _ ix =>
    rw [build] at hit
    obtain ⟨w, found, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, hx, call⟩ := Option.bind_eq_some_iff.mp tail
    exact Local.call_exact (known i w found) (ix known hx) call
  | case14 _ _ _ _ _ ig ix iy =>
    rw [build] at hit
    obtain ⟨a, hg, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, hx, next⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, hy, eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    exact (ig known hg).handler (ix a (known.bind _) hx) (iy a (known.arm _ _) hy)
  | case15 => simp_all only [build, reduceCtorEq]

end Yulang.Demand.Interface
