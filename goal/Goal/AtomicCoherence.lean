import Goal.AtomUnionOrder
import Goal.AtomDomain
import Goal.ClosedBounds
import Goal.FiniteModelSearch

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.AtomicCoherence

open AtomOrderExact AtomUnionOrder

def Guarantee (d : Demand) (p : MonoTy) : Prop :=
  ∀ (c : CastTable) (k : Nat) (q : Probe), q.holdsAt c k p → q.holdsAt c k d

def headWitness (source : List Head) : {p : Polarity} → Ty Empty p → Bool
  | _,.never => true
  | _,.int => AtomDomain.includes source .int
  | _,.bool => AtomDomain.includes source .bool
  | _,.unit => AtomDomain.includes source .unit
  | _,.nominal i => AtomDomain.includes source (.nominal i)
  | _,.inter a b => headWitness source a || headWitness source b
  | _,_ => false
termination_by structural _ d => d

private def topNominal : {p : Polarity} → Ty Empty p → Nat
  | _,.nominal i => i+1
  | _,.inter a b => max (topNominal a) (topNominal b)
  | _,_ => 0
termination_by structural _ t => t

private def pointing (heads : List Head) (to : Nat) : CastTable :=
  fun origin target => origin ∈ heads ∧ target = .nominal to

private theorem atom_probes_eq (h : Head) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (atom .producer h) ↔ q.holdsAt c k (atom .demand h) := by
  cases h <;> cases k <;> cases q <;> rfl

private theorem member_observes (tree : AtomTree) (h : Head)
    (member : h ∈ tree.heads) (c : CastTable) (k : Nat) (q : Probe)
    (observed : q.holdsAt c k tree.ty) :
    q.holdsAt c k (atom .producer h) := by
  induction tree with
  | bottom => simp [AtomTree.heads] at member
  | atom known =>
    have equal := List.mem_singleton.mp member
    subst known
    exact observed
  | fork l r lIH rIH =>
    have pair : q.holdsAt c k l.ty ∧ q.holdsAt c k r.ty := by
      cases k <;> cases q <;> first | exact observed | simp [Probe.holdsAt,Probe.step]
    rcases List.mem_append.mp member with left | right
    · exact lIH left pair.1
    · exact rIH right pair.2

private theorem any_tree_points (tree : AtomTree) (heads : List Head) (to : Nat)
    (contained : ∀ h ∈ tree.heads, h∈heads) :
    (Probe.nominal to).holdsAt (pointing heads to) 0 tree.ty := by
  induction tree with
  | bottom => exact FunctionOrder.neverProbe _ _ _
  | atom h =>
    have cast : pointing heads to h (.nominal to) := ⟨contained h List.mem_cons_self,rfl⟩
    cases h <;> exact Or.inr cast
  | fork a b h i =>
    exact ⟨h (fun k mem => contained k (List.mem_append_left _ mem)),
      i (fun k mem => contained k (List.mem_append_right _ mem))⟩

private theorem witness_gives (tree : AtomTree) (d : Demand) (test : headWitness tree.heads d = true) :
    Guarantee d tree.ty := by
  cases d with
  | param impossible => exact nomatch impossible
  | never => intro c k q _; exact FunctionOrder.neverProbe c k q
  | int =>
    intro c k q observed
    exact (atom_probes_eq .int c k q).mp
      (member_observes tree .int ((AtomDomain.includes_iff _ _).mp test) c k q observed)
  | bool =>
    intro c k q observed
    exact (atom_probes_eq .bool c k q).mp
      (member_observes tree .bool ((AtomDomain.includes_iff _ _).mp test) c k q observed)
  | unit =>
    intro c k q observed
    exact (atom_probes_eq .unit c k q).mp
      (member_observes tree .unit ((AtomDomain.includes_iff _ _).mp test) c k q observed)
  | nominal i =>
    intro c k q observed
    exact (atom_probes_eq (.nominal i) c k q).mp
      (member_observes tree (.nominal i) ((AtomDomain.includes_iff _ _).mp test) c k q observed)
  | inter l r =>
    have cases := Bool.or_eq_true_iff.mp test
    intro c k q observed
    apply (Order.demand_inter_probes c l r k q).mpr
    exact cases.elim (fun h => .inl (witness_gives tree l h c k q observed))
      (fun h => .inr (witness_gives tree r h c k q observed))
  | _ => contradiction
termination_by sizeOf d
decreasing_by all_goals subst_vars; simp_wf; simp +arith

private theorem probe_realizes_check (heads : List Head) (d : Demand) (name : Nat)
    (fresh : topNominal d ≤ name) :
    (Probe.nominal name).holdsAt (pointing heads name) 0 d ↔ headWitness heads d = true := by
  cases d with
  | param impossible => exact nomatch impossible
  | inter a b =>
    have l : topNominal a ≤ name := Nat.le_trans (Nat.le_max_left _ _) fresh
    have r : topNominal b ≤ name := Nat.le_trans (Nat.le_max_right _ _) fresh
    exact (or_congr (probe_realizes_check heads a name l) (probe_realizes_check heads b name r)).trans
      Bool.or_eq_true_iff.symm
  | nominal nat =>
    have diff : nat ≠ name := by simp [topNominal] at fresh; omega
    simp [Probe.holdsAt,Probe.step,pointing,headWitness,diff,AtomDomain.includes_iff]
  | _ => simp [Probe.holdsAt,Probe.step,pointing,headWitness,AtomDomain.includes_iff]
termination_by sizeOf d
decreasing_by all_goals subst_vars; simp_wf; simp +arith

/-- Exact pair compatibility for a union of positive rigid atoms/bottom,
against an arbitrary negative type. Necessity tests one genuinely fresh
nominal head; empty-table testing alone would miss union collisions. -/
theorem atomic_exact (tree : AtomTree) (d : Demand) :
    headWitness tree.heads d = true ↔ Guarantee d tree.ty := by
  refine ⟨witness_gives tree d,?_⟩
  intro global
  let fresh := topNominal d
  exact (probe_realizes_check tree.heads d fresh (Nat.le_refl _)).mp
    (global _ 0 (.nominal fresh) (any_tree_points tree tree.heads fresh (fun _ h => h)))

def supported : MonoTy → Bool
  | .any => true
  | t => (AtomUnionOrder.read t).isSome

def check (d : Demand) : MonoTy → Bool
  | .any => true
  | p => ((AtomUnionOrder.read p).map (fun tree => headWitness tree.heads d)).getD false

theorem check_sound (d : Demand) (p : MonoTy) (approved : check d p = true) :
    Guarantee d p := by
  by_cases any : p = .any
  · subst p
    intro c k q h
    cases k <;> cases q <;> simp_all [Probe.holdsAt,Probe.step]
  · have nonAny : check d p = ((AtomUnionOrder.read p).map (fun t => headWitness t.heads d)).getD false := by
      cases p <;> first | contradiction | rfl
    rw [nonAny] at approved
    cases looked : AtomUnionOrder.read p with
    | none => simp [looked] at approved
    | some tree =>
      have value : headWitness tree.heads d = true := by simpa [looked] using approved
      rw [AtomUnionOrder.read_exact _ _ looked]
      exact (atomic_exact tree d).mp value

theorem check_exact (d : Demand) (p : MonoTy) (known : supported p = true) :
    check d p = true ↔ Guarantee d p := by
  refine ⟨check_sound d p,?_⟩
  intro passes
  by_cases any : p = .any
  · subst p; rfl
  · have nonAny : supported p = (AtomUnionOrder.read p).isSome ∧
        check d p = ((AtomUnionOrder.read p).map (fun t => headWitness t.heads d)).getD false := by
      cases p <;> first | contradiction | exact ⟨rfl,rfl⟩
    rw [nonAny.1] at known
    rw [nonAny.2]
    cases looked : AtomUnionOrder.read p with
    | none => simp [looked] at known
    | some tree =>
      simp only [Option.map_some,Option.getD_some]
      rw [AtomUnionOrder.read_exact _ _ looked] at passes
      exact (atomic_exact tree d).mpr passes

def verify (s : Scheme) (a : Lexical.Assignment s.parameters) : Bool :=
  (List.finRange s.parameters).all (fun i => check (a .demand i) (a .producer i)) &&
    LexicalWitness.verifies s a

theorem verify_sound (s : Scheme) (a : Lexical.Assignment s.parameters) (passed : verify s a = true) :
    TypeRelabel.Model s a := by
  obtain ⟨pairs,edges⟩ := Bool.and_eq_true_iff.mp passed
  exact ⟨fun i => check_sound _ _ (List.all_eq_true.mp pairs i (by simp)),
    fun b member => LexicalWitness.checks_sound a b (List.all_eq_true.mp edges b member)⟩

theorem verify_exact (s : Scheme) (a : Lexical.Assignment s.parameters)
    (pairs : ∀ i, supported (a .producer i) = true) (edges : ClosedBounds.SupportedAt s a) :
    verify s a = true ↔ TypeRelabel.Model s a := by
  refine ⟨verify_sound s a,?_⟩
  rintro ⟨coherent,held⟩
  exact Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr (fun i _ => (check_exact _ _ (pairs i)).mpr (coherent i)),
      (ClosedBounds.verifies_iff s a edges).mpr held⟩

#print axioms atomic_exact
#print axioms verify_sound
#print axioms verify_exact
end Yulang.Goal.AtomicCoherence
