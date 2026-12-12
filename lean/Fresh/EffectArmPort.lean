import Fresh.EffectArmScope

/-! Type contracts for the effectful Source language. At a function
    boundary, offer a value of the declared domain and check the result.
    The dual operation checks each argument received by an input. -/
namespace Fresh.Effect.ArmScope
open Payload Interval
open Named (Term)

inductive Port : Shape → Type where
  | atom (t : Term) : Port .atom
  | pair (x : Port a) (y : Port b) : Port (.pair a b)
  | plain (x : Port a) (y : Port b) : Port (.plain a b)
  | handler (x : Port a) (y : Port b) : Port (.handler a b)

namespace Port
variable {a : Shape}

def terms {a} : Port a → List Term
  | .atom t => [t]
  | .pair x y | .plain x y | .handler x y => x.terms ++ y.terms

structure View (d : Rules) (a : Shape) where
  offer : Types d a
  test : Types d a → d.Condition

def view (d : Rules) {a} : Port a → View d a
  | .atom t => ⟨d.one t,fun x => d.require x t⟩
  | .pair x y =>
    let l := view d x
    let r := view d y
    ⟨(l.offer,r.offer),fun p => d.both (l.test p.1) (r.test p.2)⟩
  | .plain x y =>
    let l := view d x
    let r := view d y
    ⟨fun u => (l.test u,r.offer),fun f =>
      let p := f l.offer
      d.both p.1 (r.test p.2)⟩
  | .handler x y =>
    let l := view d x
    let r := view d y
    ⟨fun u => (d.both u.1 (l.test u.2),r.offer),fun f =>
      let p := f (pureT l.offer)
      d.both p.1 (r.test p.2)⟩

theorem exact (x : Port a) (v ρ) :
    Same v ρ a (x.view symbolic).offer (x.view (ground v ρ)).offer ∧
    ∀ l r, Same v ρ a l r →
      (Holds v ρ ((x.view symbolic).test l) ↔ (x.view (ground v ρ)).test r) := by
  induction x with
  | atom t => exact ⟨same_one v ρ t,fun _ _ m => require_exact m t⟩
  | pair _ _ left right =>
    refine ⟨⟨left.1,right.1⟩,fun _ _ m => ?_⟩
    exact (both_exact ..).trans (and_congr (left.2 _ _ m.1) (right.2 _ _ m.2))
  | plain _ _ dom cod =>
    refine ⟨fun _ _ m => ⟨dom.2 _ _ m,cod.1⟩,fun _ _ m => ?_⟩
    have p := m _ _ dom.1
    exact (both_exact ..).trans (and_congr p.1 (cod.2 _ _ p.2))
  | handler _ _ dom cod =>
    refine ⟨fun _ _ m => ⟨(both_exact ..).trans (and_congr m.1 (dom.2 _ _ m.2)),cod.1⟩,
      fun _ _ m => ?_⟩
    have p := m _ _ (Agrees.pure dom.1)
    exact (both_exact ..).trans (and_congr p.1 (cod.2 _ _ p.2))

end Port

inductive Ports : List Shape → Type where
  | nil : Ports []
  | cons (x : Port a) (xs : Ports Γ) : Ports (a :: Γ)

namespace Ports

def terms {Γ} : Ports Γ → List Term
  | .nil => []
  | .cons x xs => x.terms ++ xs.terms

def context (d : Rules) {Γ} : Ports Γ → Payload.Context d Γ
  | .nil => .empty
  | .cons x xs => (context d xs).put (pureT (x.view d).offer)

theorem exact {Γ} (xs : Ports Γ) (v ρ) :
    Match (xs.context symbolic) (xs.context (ground v ρ)) := by
  induction xs with
  | nil => exact fun _ i => nomatch i
  | cons x _ ih => exact ih.put (.pure (x.exact v ρ).1)

end Ports
end Fresh.Effect.ArmScope
