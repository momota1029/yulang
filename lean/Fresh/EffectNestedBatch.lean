import Fresh.EffectNestedReach

namespace Fresh.Effect.Branch.Regular.Nested
variable {k : Nat}

structure Watch (k : Nat) where
  input : Form (Ref k)
  policy : Policy k
  start : Nat := 0

def Watch.Fits (s : Env (Ref k)) (le : Order k) (w : Watch k) :=
  ∀ x, w.input.read s x → w.policy.Allows le w.start x

def Watch.emit (g : RowGraph k) (w : Watch k) := w.policy.collect g w.input w.start

structure Batch (k : Nat) where
  output : Form (Ref k)
  rows : Bounds (Ref k) := []
  uses : List (Watch k) := []
  base : List (Edge k) := []

def SatisfiesEdges (le : Order k) (cs : List (Edge k)) := ∀ e ∈ cs, le e.1 e.2

def translate : List (Need k) → Option (List (Edge k))
  | [] => some []
  | .fail :: _ => none
  | .pass :: es => translate es
  | .le i j :: es => (translate es).map ((i,j) :: ·)

theorem translate_exact (le : Order k) (needs) :
    (∃ cs, translate needs = some cs ∧ SatisfiesEdges le cs) ↔
    ∀ e ∈ needs, e.Holds le := by
  induction needs with
  | nil => simp [translate,SatisfiesEdges]
  | cons e es ih =>
    cases e with
    | fail => simp [translate,Need.Holds]
    | pass => simp only [translate,ih,List.forall_mem_cons,Need.Holds,true_and]
    | le =>
      rw [List.forall_mem_cons,← ih,translate]
      cases translate es <;> simp only [Option.map_some,Option.map_none,
        Option.some.injEq,exists_eq_left',reduceCtorEq,false_and,exists_false,and_false,
        SatisfiesEdges,Need.Holds,List.forall_mem_cons]

namespace Batch
variable (b : Batch k)

def Meets (le : Order k) (s : Env (Ref k)) :=
  Satisfies b.rows s ∧ SatisfiesEdges le b.base ∧ ∀ w ∈ b.uses, w.Fits s le

def roots := b.output :: b.uses.map Watch.input
def table := run b.rows b.roots
def leastRows := solution b.rows b.roots
def edges := (translate (b.uses.flatMap (Watch.emit b.table))).map (b.base ++ ·)

theorem emit_exact {w} (m : w ∈ b.uses) (le : Order k) :
    (∀ e ∈ w.emit b.table, e.Holds le) ↔ w.Fits b.leastRows le := by
  have h : w.input ∈ b.roots := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  rw [Watch.emit,table,run,Policy.collect_exact]
  exact ⟨fun f x p => f x ((exact_node h x).mpr p),
    fun f x p => f x ((exact_node h x).mp p)⟩

theorem edges_exact (le : Order k) :
    (∃ cs, b.edges = some cs ∧ SatisfiesEdges le cs) ↔ b.Meets le b.leastRows := by
  have split (cs) : SatisfiesEdges le (b.base ++ cs) ↔
      SatisfiesEdges le b.base ∧ SatisfiesEdges le cs := List.forall_mem_append
  have exactUses : (∀ w ∈ b.uses, ∀ e ∈ w.emit b.table, e.Holds le) ↔
      ∀ w ∈ b.uses, w.Fits b.leastRows le :=
    ⟨fun f w h => (b.emit_exact h le).mp (f w h),
      fun f w h => (b.emit_exact h le).mpr (f w h)⟩
  have sat : Satisfies b.rows b.leastRows := solution_ok _ _
  rw [Meets,and_iff_right sat,← exactUses,← List.forall_mem_flatMap,
    ← translate_exact,edges]
  cases translate (b.uses.flatMap (Watch.emit b.table)) <;> simp [split]

theorem minimize {le s} (ok : b.Meets le s) : b.Meets le b.leastRows := by
  exact ⟨solution_ok _ _,ok.2.1,fun w h x p =>
    ok.2.2 w h x (monotone (minimum ok.1 b.roots) w.input x p)⟩

theorem edge_models {cs} (ok : b.edges = some cs) (le) :
    SatisfiesEdges le cs ↔ ∃ s, b.Meets le s := by
  have e := b.edges_exact le
  rw [ok] at e
  exact ⟨fun sat => ⟨_,e.mp ⟨_,rfl,sat⟩⟩,fun ⟨_,sat⟩ => by
    obtain ⟨_,eq,h⟩ := e.mpr (b.minimize sat)
    cases eq; exact h⟩

end Batch
end Fresh.Effect.Branch.Regular.Nested
