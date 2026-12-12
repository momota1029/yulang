import Fresh.EffectArmPort

/-! At an exported function inspect the latent computation with
    the supplied abstract argument. A probe records a use at each
    arrow, including actions passed to computation consumers. -/
namespace Fresh.Effect.ArmScope
open Interval.Named (Term)
variable {n : Nat}

def arguments (rows : Groups n) :=
  rows.support.flatMap fun p => (rows.slot p).flatMap Occurrence.args

theorem arguments_exact (rows : Groups n) (t : Term) :
    t ∈ arguments rows ↔ ∃ p, ∃ u ∈ rows.slot p, t ∈ u.args := by
  simp only [arguments,List.mem_flatMap]
  exact ⟨fun ⟨p,_,r⟩ => ⟨p,r⟩,fun ⟨p,u,m,h⟩ => ⟨p,rows.covered p u m,u,m,h⟩⟩

def Probe (n : Nat) : Shape → Type
  | .atom => Unit
  | .pair a b => Probe n a × Probe n b
  | .plain a b => Abstract n a × Probe n b
  | .handler a b => Estimate n a × Probe n b

def latent : (a : Shape) → Probe n a → Abstract n a → List Term
  | .atom, _, _ => []
  | .pair a b, p, x => latent a p.1 x.1 ++ latent b p.2 x.2
  | .plain _ b, p, f => arguments (f p.1).1 ++ latent b p.2 (f p.1).2
  | .handler _ b, p, f => arguments (f p.1).1 ++ latent b p.2 (f p.1).2

def emptyValue : (a : Shape) → Abstract n a
  | .atom => ()
  | .pair a b => (emptyValue a,emptyValue b)
  | .plain _ b | .handler _ b => fun _ => (.empty,emptyValue b)

def emptyProbe : (a : Shape) → Probe n a
  | .atom => ()
  | .pair a b => (emptyProbe a,emptyProbe b)
  | .plain a b => (emptyValue a,emptyProbe b)
  | .handler a b => ((.empty,emptyValue a),emptyProbe b)

structure Signature (Γ : List Shape) (a : Shape) where
  outer : List Nat
  payload : Shape
  reply : Shape
  resumed : Shape
  input : Port payload
  response : Port reply
  resumeResult : Port resumed
  captures : Ports Γ
  answer : Port a

namespace Signature
variable {Γ : List Shape} {a : Shape} (sig : Signature Γ a)

def bindings := Shape.plain sig.reply sig.resumed :: sig.payload :: Γ

def context : Ports sig.bindings :=
  .cons (.plain sig.response sig.resumeResult) (.cons sig.input sig.captures)

def exports (rows : Estimate n a) (p : Probe n a) :=
  sig.answer.terms ++ sig.resumeResult.terms ++ sig.captures.terms ++
    arguments rows.1 ++ latent a p rows.2

def contained (rows : Estimate n a) (p : Probe n a) :=
  (sig.exports rows p).all (closed sig.outer)

theorem contained_exact (rows : Estimate n a) (p : Probe n a) :
    sig.contained rows p = true ↔
      ∀ t ∈ sig.exports rows p, Stable sig.outer t := by
  simp only [contained,List.all_eq_true,closed_exact]

theorem row_stable {rows : Estimate n a} {p} (ok : sig.contained rows p = true)
    {key u} (mem : u ∈ rows.1.slot key) {t} (arg : t ∈ u.args) : Stable sig.outer t := by
  apply (sig.contained_exact ..).mp ok
  exact List.mem_append_left _ (List.mem_append_right _
    ((arguments_exact ..).mpr ⟨key,u,mem,arg⟩))

end Signature
end Fresh.Effect.ArmScope
