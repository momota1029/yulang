import Fresh.EffectRecDecide

/-! All upper demands must hold in one solution. Lower constraints
    are closed once. A conclusion stays available for later queries. -/
namespace Fresh.Effect.Branch.Regular

structure Query (A : Type) where
  input : Form A
  demand : Demand A Nat
  start : Nat := 0

variable {A : Type}

def Query.Holds (s : Env A) (q : Query A) :=
  ∀ p, q.input.read s p → q.demand.Allows q.start p

def Valid (cs : Bounds A) (qs : List (Query A)) (s : Env A) :=
  Satisfies cs s ∧ ∀ q ∈ qs, q.Holds s

def roots (out : Form A) (qs : List (Query A)) := out :: qs.map Query.input

variable [DecidableEq A]

def Query.check (g : Table (Form A) A) (q : Query A) := q.demand.check g q.input q.start

def infer (cs : Bounds A) (qs : List (Query A)) (out : Form A) :=
  let g := run cs (roots out qs)
  if qs.all (Query.check g) then some g else none

theorem query_exact (cs : Bounds A) (out) {qs : List (Query A)} {q} (m : q ∈ qs) :
    q.check (run cs (roots out qs)) = true ↔ q.Holds (solution cs (roots out qs)) := by
  have mem : q.input ∈ roots out qs := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  rw [Query.check,run,Demand.check_exact]
  exact ⟨fun h p x => h p ((exact_node mem p).mpr x),
         fun h p x => h p ((exact_node mem p).mp x)⟩

theorem infer_iff {cs : Bounds A} {qs out g} :
    infer cs qs out = some g ↔
      g = run cs (roots out qs) ∧ Valid cs qs (solution cs (roots out qs)) := by
  unfold infer
  dsimp only
  split
  · rename_i h
    have v : Valid cs qs (solution cs (roots out qs)) :=
      ⟨solution_ok _ _,fun q m => (query_exact _ _ m).mp (List.all_eq_true.mp h q m)⟩
    simp [v,eq_comm]
  · rename_i h
    constructor
    · intro no; contradiction
    · rintro ⟨_,_,yes⟩
      exact False.elim (h (List.all_eq_true.mpr fun q m => (query_exact _ _ m).mpr (yes q m)))

theorem complete {cs : Bounds A} {qs s} (ok : Valid cs qs s) (out) :
    infer cs qs out = some (run cs (roots out qs)) := by
  refine infer_iff.mpr ⟨rfl,solution_ok _ _,?_⟩
  intro q m
  apply (query_exact _ _ m).mp
  rw [Query.check,run,Demand.check_exact]
  exact fun p h => ok.2 q m p (least (expand ok.1 _) h)

theorem infer_exact (cs : Bounds A) (qs out) :
    (∃ g, infer cs qs out = some g) ↔ ∃ s, Valid cs qs s := by
  constructor
  · rintro ⟨g,h⟩; exact ⟨_,(infer_iff.mp h).2⟩
  · rintro ⟨s,h⟩; exact ⟨_,complete h out⟩

theorem rejection (cs : Bounds A) (qs out) :
    infer cs qs out = none ↔ ¬ ∃ s, Valid cs qs s := by
  rw [← infer_exact cs qs out,← Option.isSome_iff_exists,Option.not_isSome_iff_eq_none]

theorem principal {cs : Bounds A} {qs out g} (ok : infer cs qs out = some g) (p) :
    accepts g out p = true ↔ ∀ s, Valid cs qs s → out.read s p := by
  obtain ⟨rfl,v⟩ := infer_iff.mp ok
  rw [accepts_exact]
  exact ⟨fun h s b => least (expand b.1 _) h,
    fun all => (exact_node (roots := roots out qs) (.head _) p).mpr (all _ v)⟩

theorem later {cs : Bounds A} {qs out g} (ok : infer cs qs out = some g)
    (m : Demand A Nat) (start) :
    m.check g out start = true ↔
      ∃ s, Valid cs qs s ∧ (Query.mk out m start).Holds s := by
  obtain ⟨rfl,v⟩ := infer_iff.mp ok
  rw [run,Demand.check_exact]
  constructor
  · intro h
    exact ⟨_,v,fun p x => h p ((exact_node (roots := roots out qs) (.head _) p).mpr x)⟩
  · rintro ⟨s,b,f⟩ p x
    exact f p (least (expand b.1 _) x)

end Fresh.Effect.Branch.Regular
