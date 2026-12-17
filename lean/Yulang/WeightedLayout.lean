import Yulang.JointLayout
namespace Yulang.WeightedLayout
open JointLayout

/-- Integer squared deviation from a target. -/
def deviation (a b : Nat) := (a - b)^2 + (b - a)^2

/-- Total squared deviation for equal shares, with the remainder
assigned to the earliest gaps. -/
def spread (n total target : Nat) :=
  let q := total / n
  let r := total % n
  (n-r) * deviation q target + r * deviation (q+1) target

theorem balanced (n total target : Nat) (h : 0 < n) :
    let q := total / n
    let r := total % n
    (n-r)*q + r*(q+1) = total ∧
    spread n total target = (n-r)*deviation q target + r*deviation (q+1) target := by
  intro q r
  constructor
  · have lt : r < n := Nat.mod_lt _ h
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt lt),
      Nat.add_comm]
    exact Nat.mod_add_div _ _
  · rfl

structure Gap where
  low : Nat
  normal : Nat
  high : Nat
  deriving Repr

def Gap.legal (g : Gap) (room n t : Nat) :=
  n*g.low ≤ t ∧ t ≤ n*g.high ∧ t ≤ room

instance (g : Gap) (room n t : Nat) : Decidable (g.legal room n t) := by
  unfold Gap.legal
  infer_instance

def Gap.options (g : Gap) (room n : Nat) :=
  (List.range (min room (n*g.high) + 1)).filter (fun t => decide (g.legal room n t))

theorem Gap.mem {g : Gap} {room n t : Nat} :
    t ∈ g.options room n ↔ g.legal room n t := by
  simp [Gap.options, Gap.legal]
  omega

def Gap.choose (g : Gap) (room n : Nat) (energy : Nat → Nat) :=
  (g.options room n).minOn? (fun t => [energy t,t])

theorem Gap.best (g : Gap) (room n : Nat) (energy : Nat → Nat) :
    (∀ t ∈ g.choose room n energy, g.legal room n t) ∧
    (∀ u, g.legal room n u →
      ∃ t ∈ g.choose room n energy, [energy t,t] ≤ [energy u,u]) := by
  constructor
  · intro t h
    exact Gap.mem.mp (List.minOn?_mem h)
  · intro u hu
    have member := Gap.mem.mpr hu
    exact ⟨_, List.minOn?_eq_some_minOn (List.ne_nil_of_mem member),
      List.apply_minOn_le_of_mem (f := fun t => [energy t,t]) member⟩

structure Policy where
  target : Nat
  line : Nat
  tail : Nat
  tracking : Nat
  page : Nat
  gap : Nat
  space : Gap

def normalize (scale cost : Nat) := cost * 1000000000 / scale^2

def Policy.horizontal (p : Policy) (width used em gaps : Nat) (last hard : Bool) :=
  let taken := if hard then 0 else budget (width-used) em gaps
  let cost := if last then p.tail * (p.target * width - 100 * used)^2
    else 10000 * (p.line * (width-used)^2 + p.tracking * spread gaps taken 0)
  normalize (100 * width) cost

def Policy.vertical (p : Policy) (room n t : Nat) :=
  p.page * (room - t)^2 + p.gap * spread n t p.space.normal

def Policy.close (p : Policy) (height rows gaps : Nat) : Option Nat := do
  let room := height - 1000 * rows
  let cost := p.vertical room gaps
  let total ← p.space.choose room gaps cost
  return normalize height (cost total)

/-- Extend the fixed-row state by counting the inter-paragraph spaces
on the current page. The actual gap widths can wait until it closes. -/
structure Sheet where
  paper : Paper
  height : Nat
  em : Nat
  policy : Policy
  heading : List Bool
  internal : List Nat
  before : List Nat

namespace Sheet
variable (s : Sheet)

def state (n used gaps : Nat) :=
  if n = 0 then 0 else (s.paper.state n used - 1) * s.paper.rows + gaps + 1

def edges (k : Nat) : List (Nat × Line) := Id.run do
  let rows := s.paper.rows
  let old := (k-1) / rows + 1
  let gaps := (k-1) % rows
  let used := (old-1) % rows
  let n := (old-1) / rows + 1
  let i := s.paper.parts.length - n
  return (s.paper.edges old).filterMap fun (_,action) => do
    let m := action.remaining
    if action.page && s.heading[i]?.getD false then none else
      let run := (s.paper.parts.drop i).take (n-m)
      let last := run.getLast?.any (·.last)
      let hard := run.getLast?.any (·.piece.hard)
      let width := LineBreaking.Paragraph.width (run.map Part.piece) - (run.tail.map Part.join).sum
      let tracks := ((s.internal.drop i).take (n-m)).sum +
        ((s.before.drop (i+1)).take (n-m-1)).sum
      let x := s.policy.horizontal s.paper.width width s.em tracks last hard
      if action.page then
        let y ← s.policy.close s.height (used+1) gaps
        return (s.state m 0 0, ⟨m,true,x+y,0⟩)
      else
        return (s.state m (used+1) (gaps+last.toNat), ⟨m,false,x,0⟩)

def start := s.state s.paper.parts.length 0 0

def solve := (Paths.table s.edges score s.start)[s.start]?.join

/-- Every transition contributes its combined charge to the third
coordinate. The fourth coordinate is always zero. -/
theorem correct : Paths.Correct s.edges score s.start s.solve :=
  Paths.table_correct s.edges score score_mono s.start s.start (Nat.le_refl _)

theorem impossible : s.solve = none ↔ ¬ ∃ xs, Paths.Legal s.edges s.start xs := by
  constructor
  · rintro h ⟨xs,hx⟩
    obtain ⟨_,mem,_⟩ := s.correct.2 _ hx
    simp [h] at mem
  · intro h
    cases e : s.solve with
    | none => rfl
    | some xs => exact False.elim (h ⟨xs,s.correct.1 xs e⟩)

end Sheet
end Yulang.WeightedLayout
