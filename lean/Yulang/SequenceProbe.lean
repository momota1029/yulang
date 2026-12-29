import Yulang.SequenceBounds

/-!
# Reopening sequence links in an inference probe (§6.5)

The input is a graph of port representatives *after* ordinary equations
and option selections. A fact (x,c) says that x supplies a sequence
whose item has the type at c. It is not an equality between x and c.
A link (s,t), in contrast, reopens an equation between s and t.

Reports contain the facts in reverse discovery order. A join may use
whichever incoming witness completed it. A read of a sequence-valued
element can itself feed another read. Both depend on earlier evidence;
a bare cycle cannot certify itself. Coverage is relative to the item
representatives selected in the report.
-/
namespace Yulang.SequenceProbe

open CommonNominalCarrier (Ty Equivalent subtype_refl subtype_trans)
open SequenceBounds (seq seq_iff)
local infix:50 " ⊑ " => CommonNominalCarrier.Subtype

abbrev Link := Nat × Nat

structure Graph where
  heads : List Link
  arms : List Link
  reads : List Link

def seen (facts : List Link) (id : Nat) := facts.any fun p => p.1 == id

def ready (g : Graph) (facts : List Link) (id : Nat) :=
  g.arms.all fun p => p.2 != id || seen facts p.1

def links (g : Graph) (facts : List Link) : List Link :=
  g.arms.filter (fun p => ready g facts p.2) ++
  g.reads.flatMap fun r => facts.filterMap fun p =>
    if p.1 == r.1 && seen facts p.2 then some (p.2, r.2) else none

def justified (g : Graph) (facts : List Link) (step : Link) : Bool :=
  g.heads.contains step || (links g facts).any fun e =>
    e.2 == step.1 && facts.contains (e.1, step.2)

def ordered (g : Graph) : List Link → Bool
  | [] => true
  | p :: ps => ordered g ps && justified g ps p

def check (g : Graph) (facts kept : List Link) : Bool :=
  ordered g facts &&
  g.heads.all (fun p => seen facts p.1) &&
  (links g facts).all (fun e => kept.contains e && seen facts e.2) &&
  kept.all (links g facts).contains

theorem seen_iff (facts : List Link) (id : Nat) :
    seen facts id = true ↔ ∃ c, (id,c) ∈ facts := by
  simp only [seen, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨s,c⟩, h, rfl⟩
    exact ⟨c,h⟩
  · exact fun ⟨c,h⟩ => ⟨(id,c),h,rfl⟩

theorem ready_iff (g : Graph) (facts : List Link) (id : Nat) :
    ready g facts id = true ↔ ∀ s, (s,id) ∈ g.arms → ∃ c, (s,c) ∈ facts := by
  simp only [ready, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, seen_iff]
  constructor
  · exact fun h s arm => (h (s,id) arm).resolve_left (fun f => f rfl)
  · rintro h ⟨s,t⟩ arm
    by_cases eq : t = id
    · subst t; exact .inr (h s arm)
    · exact .inl eq

/-- The enabled equations have a direct specification in terms of
the original multigraph. Repeated arms license the same link. -/
theorem links_iff (g : Graph) (facts : List Link) (s t : Nat) :
    (s,t) ∈ links g facts ↔
    ((s,t) ∈ g.arms ∧ ∀ u, (u,t) ∈ g.arms → ∃ c, (u,c) ∈ facts) ∨
    (∃ r, (r,t) ∈ g.reads ∧ (r,s) ∈ facts ∧ ∃ c, (s,c) ∈ facts) := by
  simp only [links, List.mem_append, List.mem_filter, ready_iff, List.mem_flatMap,
    List.mem_filterMap]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨⟨r,i⟩, read, ⟨x,y⟩, fact, found⟩
    split at found
    · next h =>
      simp only [Bool.and_eq_true, beq_iff_eq, seen_iff] at h
      obtain ⟨rfl,known⟩ := h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
      exact ⟨_,read,fact,known⟩
    · contradiction
  · rintro ⟨r,read,fact,h⟩
    exact ⟨(r,t),read,(r,s),fact,by simp [seen_iff, h]⟩

theorem check_iff (g : Graph) (facts kept : List Link) :
    check g facts kept = true ↔
      ordered g facts = true ∧ (∀ p ∈ g.heads, ∃ c, (p.1,c) ∈ facts) ∧
      (∀ p ∈ links g facts, p ∈ kept ∧ ∃ c, (p.2,c) ∈ facts) ∧
      (∀ p ∈ kept, p ∈ links g facts) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, seen_iff, List.contains_iff_mem, and_assoc]

/-- A sequence type at the normalized head, before weakening the
result of a read at any downstream consumer. -/
def At (name : Nat) (σ : Nat → Ty) (x : Nat) (a : Ty) :=
  Equivalent (σ x) (seq name a)

/-- Obligations of the input, independent of the report. An arm can
flow to a general union, but a join supplied exclusively by sequences
has one sequence head. A built-in read returns the stored element.
No assumption mentions the traversal order or the restored equations. -/
structure Model (name : Nat) (g : Graph) (σ : Nat → Ty) : Prop where
  head : ∀ p ∈ g.heads, At name σ p.1 (σ p.2)
  flow : ∀ p ∈ g.arms, σ p.1 ⊑ σ p.2
  shared : ∀ s t, (s,t) ∈ g.arms →
    (∀ u, (u,t) ∈ g.arms → ∃ a, At name σ u a) → ∃ b, At name σ t b
  index : ∀ r t, (r,t) ∈ g.reads → ∀ a, At name σ r a → Equivalent a (σ t)

def Sound (name : Nat) (σ : Nat → Ty) (facts : List Link) :=
  ∀ p ∈ facts, At name σ p.1 (σ p.2)

variable {name : Nat} {g : Graph} {σ : Nat → Ty} {facts kept : List Link}

theorem link_sound (m : Model name g σ) (ok : Sound name σ facts)
    (s t : Nat) (h : (s,t) ∈ links g facts) : Equivalent (σ s) (σ t) := by
  rcases (links_iff ..).mp h with ⟨arm, all⟩ | ⟨r,read,fact,_⟩
  · have inputs (u) (e : (u,t) ∈ g.arms) : ∃ a, At name σ u a := by
      obtain ⟨c,hc⟩ := all u e
      exact ⟨σ c,ok _ hc⟩
    obtain ⟨a,ha⟩ := inputs s arm
    obtain ⟨b,hb⟩ := m.shared s t arm inputs
    have forward := m.flow (s,t) arm
    have same := (seq_iff name a b).mp (subtype_trans ha.2 (subtype_trans forward hb.1))
    have back := (seq_iff name b a).mpr ⟨same.2,same.1⟩
    exact ⟨forward,subtype_trans hb.1 (subtype_trans back ha.2)⟩
  · exact m.index r t read (σ s) (ok _ fact)

theorem ordered_sound (m : Model name g σ) (valid : ordered g facts = true) :
    Sound name σ facts := by
  induction facts with
  | nil => simp [Sound]
  | cons p ps ih =>
    simp only [ordered, Bool.and_eq_true, justified, Bool.or_eq_true, List.contains_iff_mem,
      List.any_eq_true, beq_iff_eq] at valid
    have ok := ih valid.1
    intro q member
    rcases List.mem_cons.mp member with rfl | old
    · rcases valid.2 with head | ⟨⟨s,t⟩, link, eq, witness⟩
      · exact m.head _ head
      · have same := link_sound m ok s t link
        have prior := ok _ witness
        rw [← eq]
        exact ⟨subtype_trans same.2 prior.1, subtype_trans prior.2 same.1⟩
    · exact ok _ old

/-- The accepted probe preserves all type assignments of the input
model, including the original directed flow constraints. -/
theorem models_iff (cert : check g facts kept = true) (name : Nat) (σ : Nat → Ty) :
    (Model name g σ ∧ ∀ p ∈ kept, Equivalent (σ p.1) (σ p.2)) ↔ Model name g σ := by
  refine ⟨And.left, fun m => ⟨m, ?_⟩⟩
  obtain ⟨valid,_,_,subset⟩ := (check_iff ..).mp cert
  intro p hp
  exact link_sound m (ordered_sound m valid) p.1 p.2 (subset _ hp)

/-- Every fully witnessed nonempty join is covered, irrespective of the
order in which its arms were processed. This also covers forwarded arms. -/
theorem join_covered (cert : check g facts kept = true) (s t : Nat)
    (arm : (s,t) ∈ g.arms) (all : ∀ u, (u,t) ∈ g.arms → ∃ c, (u,c) ∈ facts) :
    (s,t) ∈ kept ∧ ∃ c, (t,c) ∈ facts :=
  ((check_iff ..).mp cert).2.2.1 (s,t) ((links_iff ..).mpr (.inl ⟨arm,all⟩))

/-- An indexed result which is itself a known sequence remains available
for another projection, even if the receiver was discovered later. -/
theorem read_covered (cert : check g facts kept = true) (r s t c : Nat)
    (read : (r,t) ∈ g.reads) (receiver : (r,s) ∈ facts) (stored : (s,c) ∈ facts) :
    (s,t) ∈ kept ∧ ∃ d, (t,d) ∈ facts :=
  ((check_iff ..).mp cert).2.2.1 (s,t)
    ((links_iff ..).mpr (.inr ⟨r,read,receiver,c,stored⟩))

/-- If a previously fixed sequence reaches a reported witness,
its element is determined up to the same observational equivalence. -/
theorem element_equivalent (cert : check g facts kept = true) (m : Model name g σ)
    (s c : Nat) (fact : (s,c) ∈ facts) (a : Ty) (fixed : At name σ s a) :
    Equivalent a (σ c) := by
  have found := ordered_sound m ((check_iff ..).mp cert).1 _ fact
  exact (seq_iff ..).mp (subtype_trans fixed.2 found.1)

/-- Two reported sequence inputs of the same restored join cannot
hold inequivalent element types in any model of the original graph. -/
theorem common_element (cert : check g facts kept = true) (m : Model name g σ)
    (s r t a b : Nat) (x : (s,a) ∈ facts) (y : (r,b) ∈ facts)
    (left : (s,t) ∈ kept) (right : (r,t) ∈ kept) : Equivalent (σ a) (σ b) := by
  have ok := ordered_sound m ((check_iff ..).mp cert).1
  have same := ((models_iff cert name σ).mpr m).2
  have forward := subtype_trans (same _ left).1 (same _ right).2
  exact (seq_iff ..).mp (subtype_trans (ok _ x).2 (subtype_trans forward (ok _ y).1))

theorem no_unseeded_cycle (valid : ordered g facts = true) (empty : g.heads = []) :
    facts = [] := by
  induction facts with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨prior,step⟩ := Bool.and_eq_true_iff.mp valid
    have h := ih prior
    simp [justified, empty, h] at step

end Yulang.SequenceProbe
