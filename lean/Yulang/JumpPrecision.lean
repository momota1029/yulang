import Fresh.UnionPrecision

/-!
# Precision flow across scalar calls

A local call within a recursive group passes its argument into the
callee's parameter. A use outside that group imports the output, and
also imports the input/output dependency when there is one. This
dependency is computed before adding the temporary numeric edges.
In particular, the result of x+1 does not forward x's representation.
-/

namespace Yulang.Jump.Precision
open Fresh (Base)
open Fresh.Components (Path)
open Fresh.Interval.UnionFlow (Graph reach path low low_eq)
abbrev Edges := Fresh.Components.Graph

structure Rule where
  source : Nat
  target : Nat
  edge : Nat × Nat
  deriving DecidableEq

/-- Edge generation and transitivity are simultaneous. A cycle of
unsupported import dependencies cannot justify itself. -/
inductive Flow (base : Edges) (rs : List Rule) : Nat → Nat → Prop where
  | refl : Flow base rs i i
  | baseEdge : (i,j) ∈ base → Flow base rs i j
  | trans : Flow base rs i j → Flow base rs j k → Flow base rs i k
  | apply (r : Rule) : r ∈ rs → Flow base rs r.source r.target → Flow base rs r.edge.1 r.edge.2

def connected (g : Edges) (i j : Nat) := decide (j ∈ reach g [i])

theorem connected_iff {g i j} : connected g i j = true ↔ Path g i j := by
  simp [connected,path]

def enabled (g : Edges) (r : Rule) := connected g r.source r.target

def grow (g : Edges) (rs : List Rule) : Nat → Edges
  | 0 => g
  | fuel+1 => match rs.find? (enabled g) with
    | none => g
    | some r => grow (r.edge :: g) (rs.erase r) fuel

def close (g : Edges) (rs : List Rule) := grow g rs rs.length

private theorem generated (base : Edges) (rules : List Rule) (fuel : Nat)
    (g : Edges) (rs : List Rule)
    (edges : ∀ p ∈ g, Flow base rules p.1 p.2) (subset : rs ⊆ rules) :
    ∀ i j, Path (grow g rs fuel) i j → Flow base rules i j := by
  have old : ∀ i j, Path g i j → Flow base rules i j := by
    intro i j h
    induction h with
    | refl => exact .refl
    | next _ e ih => exact .trans ih (edges _ e)
  induction fuel generalizing g rs with
  | zero => exact old
  | succ n ih =>
    rw [grow]
    split
    · exact old
    rename_i r found
    have mem := List.mem_of_find?_eq_some found
    have on := List.find?_some found
    have active := connected_iff.mp on
    have link : Flow base rules r.edge.1 r.edge.2 := .apply r (subset mem) (old _ _ active)
    have more : ∀ p ∈ r.edge :: g, Flow base rules p.1 p.2 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl|prev
      · exact link
      · exact edges _ prev
    apply ih _ _ more (List.erase_subset.trans subset)
    intro i j h
    induction h with
    | refl => exact .refl
    | next _ e prev => exact .trans prev (more _ e)

private theorem complete (g : Edges) (rs : List Rule) (fuel : Nat) (enough : rs.length ≤ fuel) :
    g ⊆ grow g rs fuel ∧ ∀ r ∈ rs, Path (grow g rs fuel) r.source r.target →
      r.edge ∈ grow g rs fuel := by
  induction fuel generalizing g rs with
  | zero =>
    have : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this,grow]
  | succ n ih =>
    rw [grow]
    split
    · rename_i done
      refine ⟨List.Subset.refl _,fun r mem path => ?_⟩
      have off := List.find?_eq_none.mp done r mem
      simp [enabled,connected_iff.mpr path] at off
    rename_i r found
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨all,rest⟩ := ih (r.edge :: g) (rs.erase r)
      (by rw [List.length_erase_of_mem mem]; omega)
    refine ⟨fun _ hit => all (.tail _ hit),?_⟩
    intro t ht active
    by_cases same : t = r
    · subst t; exact all (.head _)
    exact rest t ((List.mem_erase_of_ne same).mpr ht) active

theorem close_exact {g : Edges} {rs : List Rule} {i j : Nat} :
    Path (close g rs) i j ↔ Flow g rs i j := by
  refine ⟨generated g rs _ g rs (fun p mem => .baseEdge mem) (List.Subset.refl _) _ _,?_⟩
  obtain ⟨sub,closed⟩ := complete g rs rs.length (Nat.le_refl _)
  intro h
  induction h with
  | refl => exact .refl
  | baseEdge e => exact .next .refl (sub e)
  | trans _ _ a b => exact a.trans b
  | apply r m _ hyp => exact .next .refl (closed r m hyp)

open Fresh.Interval.UnionFlow.Precision (Assignment Least solve least unique rank higher choose)
open Fresh.Interval.UnionFlow (gather read_gather rows_bound pops)

structure Site where
  caller : Nat
  target : Nat
  argument : Nat
  result : Nat

def param (f : Nat) := 2*f
def output (f : Nat) := 2*f+1

/-- All call sites contribute caller → target dependencies, including
reads of module cells. Weak links put both ends in the same group. -/
structure Network where
  uses : Edges := []
  sites : List Site := []
  seeds : List (Nat × Base) := []
  ordinary : Edges := []
  temporary : Edges := []

def Network.base (n : Network) : Edges :=
  n.sites.foldr (fun s es => if connected n.uses s.target s.caller
    then (s.argument,param s.target)::es else es) n.ordinary

def Network.rules (n : Network) : List Rule :=
  n.sites.map fun s => ⟨param s.target,output s.target,s.argument,s.result⟩

def Network.graph (n : Network) : Graph :=
  ⟨n.seeds,close n.base n.rules ++ n.temporary,[]⟩

structure Ranks where
  number : Assignment
  text : Nat → Bool

def Selected (n : Network) (r : Ranks) : Prop :=
  Least n.graph r.number ∧
  ∀ i, r.text i = true ↔ ∃ j, (j,Base.str) ∈ n.seeds ∧ Path n.graph.edges j i

def collect (n : Network) : Ranks :=
  let g := n.graph
  let text := gather [.str] g.edges g.seeds
  ⟨solve g, text.read .str⟩

theorem selected (n : Network) : Selected n (collect n) := by
  refine ⟨least _,fun i => ?_⟩
  simp only [collect,read_gather (by decide : Base.str ∈ [Base.str])]
  exact low_eq n.graph i .str

theorem determined {n : Network} {a b : Ranks} (x : Selected n a) (y : Selected n b) :
    a = b := by
  have same := unique x.1 y.1
  have sameText := funext fun i => Bool.eq_iff_iff.mpr ((x.2 i).trans (y.2 i).symm)
  cases a; cases b; congr

/-- No numeric lower bound means the integer operation. The caller's
future actual argument never enters this criterion. -/
theorem integer {n : Network} {r : Ranks} (x : Selected n r) (i : Nat) :
    r.number i = 0 ↔ ∀ j a, (j,a) ∈ n.seeds → Path n.graph.edges j i → rank a = 0 := by
  rw [determined x (selected n)]
  constructor
  · intro h j a mem flow
    have le := Fresh.Interval.UnionFlow.Precision.lower n.graph i j a mem flow
    exact Fin.le_antisymm (Fin.le_trans le (Fin.le_of_eq h)) (Fin.zero_le _)
  intro none
  exact Fin.le_antisymm (Fresh.Interval.UnionFlow.Precision.upper n.graph i 0 fun j a m p =>
    Fin.le_of_eq (none _ _ m p)) (Fin.zero_le _)

/-- The three final multi-source scans. This excludes the separate
dependency and forwarding searches, and adjacency lookup costs. -/
theorem rank_work (g : Graph) :
    pops (Fresh.Interval.UnionFlow.Precision.scan g).sets +
    pops (gather [.str] g.edges g.seeds).sets ≤ 3 * (g.seeds.length + g.edges.length) := by
  have a := Fresh.Interval.UnionFlow.Precision.bound g
  have b := rows_bound [Base.str] g.edges g.seeds
  simp only [List.length_cons,List.length_nil] at b
  omega

/-- Independent path judgment. A temporary edge may relay numeric
precision but cannot justify an imported input-to-result path. -/
inductive Carries (n : Network) : Nat → Nat → Prop where
  | ordinary : Flow n.base n.rules i j → Carries n i j
  | temporary : (i,j) ∈ n.temporary → Carries n i j
  | trans : Carries n i j → Carries n j k → Carries n i k

theorem carries_iff {n : Network} {i j : Nat} :
    Path n.graph.edges i j ↔ Carries n i j := by
  constructor
  · intro p
    induction p with
    | refl => exact .ordinary .refl
    | next _ e ih =>
      apply Carries.trans ih
      rcases List.mem_append.mp e with e | e
      · exact .ordinary (close_exact.mp (.next .refl e))
      exact .temporary e
  intro p
  induction p with
  | ordinary h => exact (close_exact.mpr h).mono (List.subset_append_left _ _)
  | temporary m => exact .next .refl (List.mem_append_right _ m)
  | trans _ _ x y => exact x.trans y

open Fresh.Interval.UnionFlow.Precision (Rank upper lower)

/-- Determine every bit of the assignment by paths from source
evidence alone. An unconstrained parameter has no positive witness. -/
def ByPaths (n : Network) (r : Ranks) :=
  (∀ i k, r.number i ≤ k ↔ ∀ j a, (j,a) ∈ n.seeds → Carries n j i → rank a ≤ k) ∧
  (∀ i, r.text i = true ↔ ∃ j, (j,Base.str) ∈ n.seeds ∧ Carries n j i)

theorem by_paths (n : Network) : ByPaths n (collect n) := by
  constructor
  · intro i k
    exact ⟨fun h j a m p => Fin.le_trans (lower n.graph i j a m (carries_iff.mpr p)) h,
      fun h => upper n.graph i k fun j a m p => h j a m (carries_iff.mp p)⟩
  intro i
  rw [(selected n).2 i]
  simp only [carries_iff]

theorem selected_iff {n : Network} {r : Ranks} : Selected n r ↔ ByPaths n r := by
  constructor
  · intro h; rw [determined h (selected n)]; exact by_paths n
  intro h
  have x := by_paths n
  have eq : r.number = (collect n).number := by
    funext i
    have compare (k : Rank) : r.number i ≤ k ↔ (collect n).number i ≤ k :=
      (h.1 i k).trans (x.1 i k).symm
    exact Fin.le_antisymm ((compare _).mpr (Fin.le_refl _)) ((compare _).mp (Fin.le_refl _))
  have text := funext fun i => Bool.eq_iff_iff.mpr ((h.2 i).trans (x.2 i).symm)
  refine ⟨?_,?_⟩
  · rw [eq]; exact (selected n).1
  rw [text]; exact (selected n).2

end Yulang.Jump.Precision
