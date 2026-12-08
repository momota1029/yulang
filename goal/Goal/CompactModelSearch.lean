import Goal.FiniteModelSearch

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.CompactModelSearch

open TypeRelabel FiniteModelSearch GroundCheck

private theorem renamed_bound_names {α : Type} (p : Perm) (b : Bound α) :
    boundNames (relabelBound (diagonal p) b) = (boundNames b).map p.forward := by
  cases b <;> simp [boundNames,relabelBound,names_relabel]

theorem renamed_scheme_names (p : Perm) (s : Scheme) :
    schemeNames (relabelScheme (diagonal p) s) = (schemeNames s).map p.forward := by
  have edges (bounds : List (Bound (Fin s.parameters))) :
      (bounds.map (relabelBound (diagonal p))).flatMap boundNames =
        (bounds.flatMap boundNames).map p.forward := by
    induction bounds with
    | nil => rfl
    | cons first rest ih =>
      simp [List.flatMap_cons,renamed_bound_names,ih]
  simp only [schemeNames,relabelScheme,List.map_append,names_relabel,edges]

def namePermutation (s : Scheme) : Relabel :=
  diagonal (packNames 0 ((schemeNames s).eraseDups))

def compact (s : Scheme) : Scheme := relabelScheme (namePermutation s) s

private theorem compact_names_bound (s : Scheme) (i : Nat) (used : i ∈ schemeNames (compact s)) :
    i < (schemeNames s).eraseDups.length := by
  rw [compact,namePermutation,renamed_scheme_names] at used
  obtain ⟨j,original,rfl⟩ := List.mem_map.mp used
  have present : j ∈ (schemeNames s).eraseDups := List.mem_eraseDups.mpr original
  have ready := (pack_names_correct 0 ((schemeNames s).eraseDups)).2 j present
  simpa using ready

theorem compact_cut (s : Scheme) : sourceCut (compact s) ≤ (schemeNames s).eraseDups.length := by
  have foldStep (limit : Nat) (items : List Nat) (initial : Nat) (start : initial ≤ limit)
      (small : ∀ k ∈ items, k<limit) :
      items.foldl (fun bigger i => max bigger (i+1)) initial ≤ limit := by
    induction items generalizing initial with
    | nil => exact start
    | cons head tail ih =>
      apply ih
      · exact Nat.max_le.mpr ⟨start,small head List.mem_cons_self⟩
      · intro k mem; exact small k (List.mem_cons_of_mem _ mem)
  exact foldStep _ _ 0 (Nat.zero_le _) (compact_names_bound s)

/-- Preprocessing makes the enumerable alphabet depend on the number of
authored names, not on the maximum raw numeric identifier. -/
theorem alphabet_bound (s : Scheme) (cap : Nat) :
    alphabet (compact s) cap ≤ (schemeNames s).eraseDups.length+s.parameters*(2*cap) := by
  change sourceCut (compact s)+s.parameters*(2*cap) ≤ _
  exact Nat.add_le_add_right (compact_cut s) _

theorem model_equiv (r : Relabel) (s : Scheme) (a : Lexical.Assignment s.parameters) :
    Model (relabelScheme r s) (relabelAssignment r a) ↔ Model s a := by
  constructor
  · rintro ⟨good,model⟩
    refine ⟨fun i => (coherence_iff r (a .demand i) (a .producer i)).mp (good i),?_⟩
    intro b original
    exact (bound_iff r a b).mp (model (relabelBound r b) (List.mem_map.mpr ⟨b,original,rfl⟩))
  · rintro ⟨good,model⟩
    refine ⟨fun i => (coherence_iff r (a .demand i) (a .producer i)).mpr (good i),?_⟩
    intro b written
    obtain ⟨old,original,rfl⟩ := List.mem_map.mp written
    exact (bound_iff r a old).mpr (model old original)

theorem size_bounded_equiv (r : Relabel) (s : Scheme) (cap : Nat) :
    (∃ a : Lexical.Assignment (relabelScheme r s).parameters,
      Model (relabelScheme r s) a ∧ Small a cap) ↔
    (∃ a : Lexical.Assignment s.parameters, Model s a ∧ Small a cap) := by
  constructor
  · rintro ⟨b,valid,small⟩
    let codec := relabelScheme r s
    let a : Lexical.Assignment codec.parameters := relabelAssignment r.inverse b
    have recover : relabelAssignment r a = b := by
      funext p i
      exact ty_left r.inverse (b p i)
    have now : Model codec (relabelAssignment r a) :=
      (congrArg (Model codec) recover).mpr valid
    refine ⟨a,(model_equiv r s a).mp now,?_⟩
    intro p i
    exact (relabel_nodeCount r.inverse (b p i)).symm ▸ small p i
  · rintro ⟨a,valid,small⟩
    refine ⟨relabelAssignment r a,(model_equiv r s a).mpr valid,?_⟩
    intro p i
    change nodeCount (relabelTy r (a p i)) ≤ cap
    rw [relabel_nodeCount]
    exact small p i

theorem compact_search_exact (s : Scheme) (cap : Nat)
    (test : Lexical.Assignment (compact s).parameters → Bool)
    (check : ∀ a, Small a cap → Numeric a (alphabet (compact s) cap) →
      (test a = true ↔ Model (compact s) a)) :
    search (compact s) cap test = true ↔
      ∃ a : Lexical.Assignment s.parameters, Model s a ∧ Small a cap :=
  (bounded_model_iff (compact s) cap test check).trans (size_bounded_equiv (namePermutation s) s cap)

def sparse : Scheme := ⟨1,[.accepts (.nominal 1200000075794) (.param 0)],.param 0⟩

theorem sparse_name_is_not_a_huge_search_alphabet : sourceCut (compact sparse) = 1 := rfl

#print axioms compact_cut
#print axioms alphabet_bound
#print axioms model_equiv
#print axioms compact_search_exact
#print axioms sparse_name_is_not_a_huge_search_alphabet
end Yulang.Goal.CompactModelSearch
