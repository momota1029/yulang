import Yulang.FoldBounds

/-! Replay one resolved Fold.fold application before graph closure.
The caller supplies the correspondence between the two curried arrows
and the port ids. The report records the actual value and effect edges,
the element lookup, the join marker and the repeated effect row.
Port numbers for values and for effects inhabit separate spaces.

The operating point of the checker is a fresh accumulator. All other
type assignments are parameters. In particular, a known receiver's
element port must supply the item, and a deferred receiver still needs
its instance resolved separately. -/
namespace Yulang.FoldGraph

open CommonNominalCarrier (Ty Row)
open FoldBounds (Step Fits Admissible)
local infix:50 " ⊑ " => CommonNominalCarrier.Subtype

abbrev Edge := Nat × Nat

structure Ports where
  receiver : Nat
  center : Option Nat
  item : Nat
  seed : Nat
  accepts : Nat
  argument : Nat
  returns : Nat
  result : Nat
  first : Nat
  second : Nat
  effects : Nat

structure Report where
  read : Edge
  values : List Edge
  rows : List Edge
  joined : Bool
  repeated : Bool

def Ports.edges (p : Ports) : List Edge :=
  p.center.toList.map (fun c => (c,p.item)) ++
    [(p.seed,p.result), (p.returns,p.result), (p.result,p.accepts), (p.item,p.argument)]

def Ports.others (p : Ports) :=
  [p.receiver,p.item,p.seed,p.accepts,p.argument,p.returns] ++ p.center.toList

def check (p : Ports) (r : Report) : Bool :=
  decide (p.result ∉ p.others ∧ r.read = (p.receiver,p.item) ∧
    r.values = p.edges ∧ r.rows = [(p.first,p.effects),(p.second,p.effects)] ∧
    r.joined = true ∧ r.repeated = true)

theorem check_iff (p : Ports) (r : Report) :
    check p r = true ↔ p.result ∉ p.others ∧ r.read = (p.receiver,p.item) ∧
    r.values = p.edges ∧ r.rows = [(p.first,p.effects),(p.second,p.effects)] ∧
    r.joined = true ∧ r.repeated = true := by
  simp only [check, decide_eq_true_eq]

variable {p : Ports} {r : Report} (σ : Nat → Ty) (ρ : Nat → Row)

def callback (p : Ports) (σ : Nat → Ty) (ρ : Nat → Row) : Step :=
  ⟨σ p.accepts, σ p.argument, σ p.returns, ρ p.first, ρ p.second⟩

def Supply (p : Ports) (σ : Nat → Ty) :=
  ∀ c ∈ p.center.toList, σ c ⊑ σ p.item

def Models (p : Ports) (r : Report) (σ : Nat → Ty) (ρ : Nat → Row) (use : Ty) : Prop :=
  (∀ link ∈ r.values, σ link.1 ⊑ σ link.2) ∧
  (∀ link ∈ r.rows, Common.rowLe (ρ link.1) (ρ link.2)) ∧
  σ p.result ⊑ use

theorem models_iff (h : check p r = true) (use : Ty) :
    Models p r σ ρ use ↔ Supply p σ ∧
    Fits (σ p.seed) (σ p.item) use (ρ p.effects) (callback p σ ρ) (σ p.result) := by
  obtain ⟨_,_,vals,rows,_⟩ := (check_iff ..).mp h
  simp only [Models, vals, rows, Ports.edges, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Supply,
    Fits, FoldBounds.step_iff, callback]
  exact ⟨fun ⟨⟨src,x,y,w,z⟩,⟨f,g⟩,v⟩ => ⟨src,x,⟨w,z,y,f,g⟩,v⟩,
    fun ⟨src,x,⟨w,z,y,f,g⟩,v⟩ => ⟨⟨src,x,y,w,z⟩,⟨f,g⟩,v⟩⟩

def bind (p : Ports) (σ : Nat → Ty) (a : Ty) (i : Nat) : Ty :=
  if i = p.result then a else σ i

theorem unchanged (h : check p r = true) (a : Ty) {i : Nat} (hi : i ∈ p.others) :
    bind p σ a i = σ i := by
  have neq : i ≠ p.result := fun e => ((check_iff ..).mp h).1 (e ▸ hi)
  simp [bind, neq]

theorem candidate_iff (h : check p r = true) (use a : Ty) :
    Models p r (bind p σ a) ρ use ↔ Supply p σ ∧
    Fits (σ p.seed) (σ p.item) use (ρ p.effects) (callback p σ ρ) a := by
  have same := @unchanged p r σ h a
  have supplied : Supply p (bind p σ a) ↔ Supply p σ := by
    unfold Supply
    apply forall_congr'
    intro c
    apply forall_congr'
    intro hc
    rw [same (by simp [Ports.others, hc]), same (by simp [Ports.others])]
  rw [models_iff _ _ h, supplied]
  have here : bind p σ a p.result = a := by simp [bind]
  unfold callback
  rw [here, same (by simp [Ports.others]), same (by simp [Ports.others]),
    same (by simp [Ports.others]), same (by simp [Ports.others]),
    same (by simp [Ports.others])]

theorem interval_iff (h : check p r = true) (use : Ty) :
    (∃ a, Models p r (bind p σ a) ρ use) ↔
    Supply p σ ∧ Admissible (σ p.item) (ρ p.effects) (callback p σ ρ) ∧
      .union (σ p.seed) (σ p.returns) ⊑ .inter (σ p.accepts) use := by
  simp only [candidate_iff σ ρ h, exists_and_left, FoldBounds.interval_iff, callback]

theorem least (h : check p r = true) (use : Ty)
    (ok : ∃ a, Models p r (bind p σ a) ρ use) :
    let lo : Ty := .union (σ p.seed) (σ p.returns)
    Models p r (bind p σ lo) ρ use ∧
      ∀ a, Models p r (bind p σ a) ρ use → lo ⊑ a := by
  simp only [candidate_iff σ ρ h, exists_and_left] at ok ⊢
  have actual := FoldBounds.least _ _ _ _ _ ok.2
  exact ⟨⟨ok.1,actual.1⟩,fun a sol => actual.2 a sol.2⟩

end Yulang.FoldGraph
