import Fresh.EffectRecForm

namespace Fresh.Effect.Branch.Regular
variable {A : Type}

/-- Compile all observations together. They may share a graph node
    with each other and with a recursive right-hand side. -/
def graph (cs : Bounds A) (roots : List (Form A)) : System (Form A) A :=
  (cs.flatMap fun c => .flow (.var c.1) c.2 .all :: c.2.rules) ++
  roots.flatMap Form.rules

theorem graph_iff (cs : Bounds A) (roots s) :
    Model (graph cs roots) s ↔
    (∀ i d, (i,d) ∈ cs → (∀ p, s d p → s (.var i) p) ∧ Model d.rules s) ∧
    ∀ d ∈ roots, Model d.rules s := by
  rw [graph,both_model]
  simp only [Model,List.forall_mem_flatMap,List.forall_mem_cons,Prod.forall,
    Rule.Holds,Select.test,forall_const]

theorem expand {cs : Bounds A} {s} (ok : Satisfies cs s) (roots) :
    Model (graph cs roots) (Form.read s) :=
  (graph_iff ..).mpr ⟨fun i d m => ⟨ok i d m,d.model _⟩,fun d _ => d.model _⟩

theorem restrict {cs : Bounds A} {s roots} (ok : Model (graph cs roots) s) :
    Satisfies cs (project s) := by
  intro i d m p v
  obtain ⟨send,inside⟩ := ((graph_iff ..).mp ok).1 _ _ m
  exact send _ (Form.into inside p v)

variable [DecidableEq A]

def run (cs : Bounds A) (roots) := solve (graph cs roots)
def solution (cs : Bounds A) (roots) := project (Path (run cs roots))

theorem solution_ok (cs : Bounds A) (roots) : Satisfies cs (solution cs roots) :=
  restrict (solved _)

theorem minimum {cs : Bounds A} {s} (ok : Satisfies cs s) (roots i x)
    (m : solution cs roots i x) : s i x := least (expand ok roots) m

theorem exact_node {cs : Bounds A} {roots d} (m : d ∈ roots) (x) :
    Path (run cs roots) d x ↔ d.read (solution cs roots) x :=
  ⟨fun h => least (expand (solution_ok cs roots) roots) h,
   Form.into (((graph_iff ..).mp (solved (graph cs roots))).2 d m) x⟩

theorem read_forced {cs : Bounds A} {roots d} (m : d ∈ roots) (x) :
    accepts (run cs roots) d x = true ↔ ∀ s, Satisfies cs s → d.read s x := by
  rw [accepts_exact]
  exact ⟨fun h s ok => least (expand ok roots) h,
    fun all => (exact_node m x).mpr (all _ (solution_ok cs roots))⟩

theorem independent (cs : Bounds A) (roots others i p) :
    solution cs roots i p ↔ solution cs others i p :=
  ⟨minimum (solution_ok cs others) roots i p,minimum (solution_ok cs roots) others i p⟩

end Fresh.Effect.Branch.Regular
