import Goal.FiniteTypeSyntax
import Goal.LexicalWitness

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FiniteModelSearch

open TypeRelabel GroundCheck FiniteTypeSyntax LexicalWitness

def alphabet (s : Scheme) (cap : Nat) : Nat :=
  sourceCut s+s.parameters*(2*cap)

def choices (K cap : Nat) : List View :=
  cross View.mk (boundedTypes K cap .producer) (boundedTypes K cap .demand)

def Small {n : Nat} (a : Lexical.Assignment n) (cap : Nat) : Prop :=
  ∀ p i, nodeCount (a p i) ≤ cap

def Numeric {n : Nat} (a : Lexical.Assignment n) (K : Nat) : Prop :=
  ∀ p i k, k ∈ names (a p i) → k<K

theorem view_membership (K cap : Nat) (v : View) :
    v ∈ choices K cap ↔
      (nodeCount v.positive ≤ cap ∧ ∀ k ∈ names v.positive, k<K) ∧
      (nodeCount v.negative ≤ cap ∧ ∀ k ∈ names v.negative, k<K) := by
  cases v with
  | mk pos neg =>
    unfold choices
    constructor
    · intro h
      obtain ⟨positive,ep,member⟩ := List.mem_flatMap.mp h
      obtain ⟨negative,en,equal⟩ := List.mem_map.mp member
      cases equal
      exact ⟨(bounded_types_exact _ _ _).mp ep,(bounded_types_exact _ _ _).mp en⟩
    · rintro ⟨lp,ln⟩
      exact cross_mem View.mk ((bounded_types_exact _ _ _).mpr lp) ((bounded_types_exact _ _ _).mpr ln)

def search (s : Scheme) (cap : Nat) (test : Lexical.Assignment s.parameters → Bool) : Bool :=
  PaletteWalk.run s.parameters (fun _ => choices (alphabet s cap) cap)
    (fun a => test (installViews a))

theorem search_exact (s : Scheme) (cap : Nat) (test : Lexical.Assignment s.parameters → Bool) :
    search s cap test = true ↔
      ∃ a : Lexical.Assignment s.parameters, Small a cap ∧ Numeric a (alphabet s cap) ∧ test a = true := by
  unfold search
  rw [PaletteWalk.exact]
  constructor
  · rintro ⟨views,permitted,hit⟩
    have supported (i : Fin s.parameters) := (view_membership _ _ _).mp (permitted i)
    refine ⟨installViews views,?_,?_,hit⟩
    · intro p i
      cases p
      · exact (supported i).1.1
      · exact (supported i).2.1
    · intro p i k used
      cases p
      · exact (supported i).1.2 k used
      · exact (supported i).2.2 k used
  · rintro ⟨a,small,numeric,hit⟩
    refine ⟨views a,?_,?_⟩
    · intro i
      exact (view_membership _ _ _).mpr
        ⟨⟨small .producer i,numeric .producer i⟩,⟨small .demand i,numeric .demand i⟩⟩
    · have eq : installViews (views a) = a := by funext p i; cases p <;> rfl
      rwa [eq]

/-- An exact ground model verifier makes fixed-size finite satisfiability
decidable by this traversal. The remaining premises are explicit: no
general verifier or uniform size cap is supplied here. -/
theorem bounded_model_iff (s : Scheme) (cap : Nat)
    (test : Lexical.Assignment s.parameters → Bool)
    (exactDecision : ∀ a, Small a cap → Numeric a (alphabet s cap) →
      (test a = true ↔ Model s a)) :
    search s cap test = true ↔ ∃ a : Lexical.Assignment s.parameters, Model s a ∧ Small a cap := by
  constructor
  · intro hit
    obtain ⟨a,small,all,yes⟩ := (search_exact s cap test).mp hit
    exact ⟨a,(exactDecision a small all).mp yes,small⟩
  · rintro ⟨a,valid,small⟩
    obtain ⟨b,model,stays,within⟩ := bounded_names_model s a cap valid small
    exact (search_exact s cap test).mpr ⟨b,stays,within,(exactDecision b stays within).mpr model⟩

#print axioms view_membership
#print axioms search_exact
#print axioms bounded_model_iff
end Yulang.Goal.FiniteModelSearch
