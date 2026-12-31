import Yulang.DemandDagSelect
import Yulang.DemandDagEnv

/-! # Build shared open computations in dependency order

Only a compound coordinate receives a register. Form guards stay
outside the cells so that sharing a value never erases its prerequisites.
-/
namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d k : Nat} {K Op : Type}
local notation "M" => model d K
local notation "E" => Expr Op K (Fin d)
local notation "F" => Form (Fin k ⊕ Nat) d K
local notation "D" => Table (Fin k ⊕ Nat) d K

local notation "G" => Arena k d K

variable [DecidableEq K]
variable {s : Op → Signature (model d K) K} {p q : Form (Fin k ⊕ Nat) d K}
  {x : Expr Op K (Fin d)} {a b c : Arena k d K} {tbl : Table (Fin k ⊕ Nat) d K}

def build (s : Op → Signature M K) : D → G → E → Option (G × F)
  | tbl, a, .var i => do return (a, ← tbl.load i)
  | _, a, .lit b => some (a, .pure (.base b))
  | _, a, .emptyRecord => some (a, .pure .emptyRecord)
  | tbl, a, .pair x y => do
    let u ← build s tbl a x
    let w ← build s tbl u.1 y
    return pin w.1 (u.2.together w.2 (.pair u.2.port.out w.2.port.out))
  | tbl, a, .fst (.pair x y) => do
    let u ← build s tbl a x
    let w ← build s tbl u.1 y
    return pin w.1 (u.2.together w.2 u.2.port.out)
  | tbl, a, .snd (.pair x y) => do
    let u ← build s tbl a x
    let w ← build s tbl u.1 y
    return pin w.1 (u.2.together w.2 w.2.port.out)
  | tbl, a, .variant l x => do
    let u ← build s tbl a x
    return pin u.1 (u.2.tag l)
  | tbl, a, .request op x => do
    let u ← build s tbl a x
    return pin u.1 (Form.request (s op) u.2)
  | tbl, a, .boundary b x => do
    let u ← build s tbl a x
    return pin u.1 (u.2.wrap b)
  | tbl, a, .branch g x y => do
    let t ← build s tbl a g
    let u ← build s tbl t.1 x
    let w ← build s tbl u.1 y
    return pin w.1 (t.2.branch u.2 w.2)
  | tbl, a, .letE x y => do
    let u ← build s tbl a x
    let w ← build s (tbl.push (some (.data u.2.port.clean))) u.1 y
    return pin w.1 (u.2.together w.2 w.2.port.out)
  | tbl, a, .app (.lam y) x => do
    let u ← build s tbl a x
    let w ← build s (tbl.push (some (.data u.2.port))) u.1 y
    return pin w.1 (u.2.beta w.2)
  | tbl, a, .app (.var i) x => do
    let f ← tbl.get i
    let u ← build s tbl a x
    return pin u.1 (← f.call u.2)
  | tbl, a, .handler op g x y => do
    let t ← build s tbl a g
    let u ← build s (tbl.push (some (.data t.2.port.clean))) t.1 x
    let w ← build s (arm tbl (s op) t.2.port) u.1 y
    return pin w.1 (Form.handler (s op).key t.2 u.2 w.2)
  | tbl, a, .fst x => do
    let u ← build s tbl a x
    return (u.1, ← select u.1 true u.2)
  | tbl, a, .snd x => do
    let u ← build s tbl a x
    return (u.1, ← select u.1 false u.2)
  | _, _, _ => none

structure Built (s : Op → Signature M K) (tbl : D) (x : E) (a b : G) (p : F) : Prop where
  valid : b.Valid
  grows : a.Extends b
  stable : Stable b.size p
  exact : ∀ {Γ v}, b.Fits v → Table.Agrees v tbl Γ → Exact s Γ v x p

private theorem finish (ha : b.Valid) (ab : a.Extends b) (hp : Stable b.size p)
    (hit : some (pin b p) = some (c, q))
    (ok : ∀ {Γ v}, b.Fits v → Table.Agrees v tbl Γ → Exact s Γ v x p) :
    Built s tbl x a c q := by
  obtain ⟨hc, bc, hq, guard, value⟩ := pinned ha hp (Option.some.inj hit)
  refine ⟨hc, ab.trans bc, hq, ?_⟩
  intro Γ v fits known t
  rw [ok (bc.fits fits) known, guard, value v fits]

theorem build_exact (ha : a.Valid) (safe : Safe a.size tbl) (hit : build s tbl a x = some (b,p)) :
    Built s tbl x a b p := by
  induction tbl, a, x using build.induct s generalizing b p with
  | case1 =>
    rw [build] at hit
    obtain ⟨_, load, eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact ⟨ha, .refl _, safe.load load, fun _ known => known.load load⟩
  | case2 =>
    cases hit
    exact ⟨ha, .refl _, .pure _, fun _ _ _ =>
      (Typing.lit_iff ..).trans (and_iff_right trivial).symm⟩
  | case3 =>
    cases hit
    exact ⟨ha, .refl _, .pure _, fun _ _ _ =>
      (Typing.emptyRecord_iff ..).trans (and_iff_right trivial).symm⟩
  | case4 _ _ _ _ ix iy =>
    rw [build] at hit
    obtain ⟨⟨b, u⟩, hx, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨c, w⟩, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    have l := ix ha safe hx
    have r := iy (b,u) l.valid (safe.weaken l.grows.1) hy
    refine finish r.valid (l.grows.trans r.grows)
      ((l.stable.weaken r.grows.1).pair r.stable) eq ?_
    intro Γ v fits known
    exact (l.exact (r.grows.fits fits) known).pair (r.exact fits known)
  | case5 _ _ _ _ ix iy =>
    rw [build] at hit
    obtain ⟨⟨b, u⟩, hx, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨c, w⟩, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    have l := ix ha safe hx
    have r := iy (b,u) l.valid (safe.weaken l.grows.1) hy
    refine finish r.valid (l.grows.trans r.grows)
      ((l.stable.weaken r.grows.1).fst r.stable) eq ?_
    intro Γ v fits known
    exact (l.exact (r.grows.fits fits) known).fst (r.exact fits known)
  | case6 _ _ _ _ ix iy =>
    rw [build] at hit
    obtain ⟨⟨b, u⟩, hx, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨c, w⟩, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    have l := ix ha safe hx
    have r := iy (b,u) l.valid (safe.weaken l.grows.1) hy
    refine finish r.valid (l.grows.trans r.grows)
      ((l.stable.weaken r.grows.1).snd r.stable) eq ?_
    intro Γ v fits known
    exact (l.exact (r.grows.fits fits) known).snd (r.exact fits known)
  | case7 _ _ j _ ix =>
    rw [build] at hit
    obtain ⟨⟨b, u⟩, hx, eq⟩ := Option.bind_eq_some_iff.mp hit
    have l := ix ha safe hx
    refine finish l.valid l.grows (l.stable.tag (l := j)) eq ?_
    intro Γ v fits known
    exact (l.exact fits known).tag
  | case8 _ _ j _ ix =>
    rw [build] at hit
    obtain ⟨⟨b, u⟩, hx, eq⟩ := Option.bind_eq_some_iff.mp hit
    have l := ix ha safe hx
    refine finish l.valid l.grows (l.stable.request (sig := s j)) eq ?_
    intro Γ v fits known
    exact (l.exact fits known).request
  | case9 _ _ j _ ix =>
    rw [build] at hit
    obtain ⟨⟨b, u⟩, hx, eq⟩ := Option.bind_eq_some_iff.mp hit
    have l := ix ha safe hx
    refine finish l.valid l.grows (l.stable.wrap (b := j)) eq ?_
    intro Γ v fits known
    exact (l.exact fits known).wrap
  | case10 _ _ _ _ _ ig ix iy =>
    rw [build] at hit
    obtain ⟨⟨a, t⟩, hg, rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨b, u⟩, hx, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨c, w⟩, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    have g := ig ha safe hg
    have l := ix (a,t) g.valid (safe.weaken g.grows.1) hx
    have r := iy (b,u) l.valid (safe.weaken (g.grows.trans l.grows).1) hy
    have ac := l.grows.trans r.grows
    refine finish r.valid (g.grows.trans ac) ((g.stable.weaken ac.1).branch
      (l.stable.weaken r.grows.1) r.stable) eq ?_
    intro Γ v fits known
    exact (g.exact (ac.fits fits) known).branch
      (l.exact (r.grows.fits fits) known) (r.exact fits known)
  | case11 _ _ _ _ ix iy =>
    rw [build] at hit
    obtain ⟨⟨b, u⟩, hx, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨c, w⟩, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    have l := ix ha safe hx
    have r := iy (b,u) l.valid ((safe.weaken l.grows.1).data l.stable.1.clean) hy
    refine finish r.valid (l.grows.trans r.grows)
      ((l.stable.weaken r.grows.1).letE r.stable) eq ?_
    intro Γ v fits known
    exact (l.exact (r.grows.fits fits) known).letE (r.exact fits (agrees_data known _))
  | case12 _ _ _ _ ix iy =>
    rw [build] at hit
    obtain ⟨⟨b, u⟩, hx, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨c, w⟩, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    have l := ix ha safe hx
    have r := iy (b,u) l.valid ((safe.weaken l.grows.1).data l.stable.1) hy
    refine finish r.valid (l.grows.trans r.grows)
      ((l.stable.weaken r.grows.1).beta r.stable) eq ?_
    intro Γ v fits known
    exact (l.exact (r.grows.fits fits) known).beta (r.exact fits (agrees_data known _))
  | case13 _ _ i _ ix =>
    rw [build] at hit
    obtain ⟨f, get, rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨b, u⟩, hx, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, call, eq⟩ := Option.bind_eq_some_iff.mp tail
    have l := ix ha safe hx
    refine finish l.valid l.grows ((safe.weaken l.grows.1).call get l.stable call) eq ?_
    intro Γ v fits known
    exact Local.call_exact (known i f get) (l.exact fits known) call
  | case14 _ _ op _ _ _ ig ix iy =>
    rw [build] at hit
    obtain ⟨⟨a, t⟩, hg, rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨b, u⟩, hx, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨c, w⟩, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    have g := ig ha safe hg
    have ctx := safe.weaken g.grows.1
    have l := ix (a,t) g.valid (ctx.data g.stable.1.clean) hx
    have r := iy (a,t) (b,u) l.valid ((ctx.arm (s op) g.stable.1).weaken l.grows.1) hy
    have ac := l.grows.trans r.grows
    refine finish r.valid (g.grows.trans ac) ((g.stable.weaken ac.1).handler
      (k := (s op).key) (l.stable.weaken r.grows.1) r.stable) eq ?_
    intro Γ v fits known
    exact (g.exact (ac.fits fits) known).handler
      (l.exact (r.grows.fits fits) (agrees_data known _)) (r.exact fits (agrees_arm known _ _))
  | case15 _ _ _ _ ix | case16 _ _ _ _ ix =>
    rw [build] at hit
    case x_4 => assumption
    obtain ⟨⟨b, u⟩, hx, tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, sel, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    have h := ix ha safe hx
    exact ⟨h.valid, h.grows, select_stable h.valid h.stable sel,
      fun fits known => select_exact fits (h.exact fits known) sel⟩
  | case17 => simp_all only [build, reduceCtorEq]

end Yulang.Demand.Interface.Dag
