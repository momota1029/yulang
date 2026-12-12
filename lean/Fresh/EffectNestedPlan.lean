import Fresh.EffectNestedPrincipal

/-! Use the checks from the existing case and shallow catch plans.
    Keep the outer shape for pattern matching, share structural nodes
    under tags and between all the checks of the block. -/
namespace Fresh.Effect.Branch.Regular.Nested
variable {n k : Nat}

def Below (le : Order k) (b : Ref k) : Data (Ref k) → Prop
  | .int a => le a b
  | .bit _ => le bool b
  | .tag _ _ => False

def Receives (s : Env (Ref k)) (le : Order k) (d : Form (Ref k)) (b : Ref k) :=
  ∀ x, d.read s x → Below le b x

def Check (s : Env (Ref k)) (le : Order k) : Open.Test → Prop
  | .impossible => False
  | .closed d => ∀ x, ¬ (lower int d).read s x
  | .integer d => Receives s le (lower int d) int
  | .boolean d => Receives s le (lower int d) bool

def Fits (s : Env (Ref k)) (le : Order k) (p : Open.Plan n) :=
  ∀ t ∈ p.tests, Check s le t

def out (k : Nat) (p : Open.Plan n) : Form (Ref k) := lower int p.out.vals

def deny : Policy k := ⟨fun _ _ => .fail,[]⟩

def watch (k : Nat) : Open.Test → Watch k
  | .impossible => ⟨.atom int,deny,0⟩
  | .closed d => ⟨lower int d,deny,0⟩
  | .integer d => ⟨lower int d,.bare int,0⟩
  | .boolean d => ⟨lower int d,.bare bool,0⟩

theorem bare_iff (s : Env (Ref k)) (le d b) :
    Watch.Fits s le ⟨d,.bare b,0⟩ ↔ Receives s le d b := by
  have h (x : Data (Ref k)) : (Policy.bare b).Allows le 0 x ↔ Below le b x := by
    cases x <;> simp [Policy.bare,Policy.Allows,Policy.below,Need.Holds,Below]
  simp only [Watch.Fits,h,Receives]

theorem watch_exact (s : Env (Ref k)) (le t) :
    (watch k t).Fits s le ↔ Check s le t := by
  have no (x : Data (Ref k)) : ¬ deny.Allows le 0 x := by
    cases x <;> simp [deny,Policy.Allows,Need.Holds]
  cases t with
  | integer | boolean => exact bare_iff ..
  | impossible | closed => simp [Watch.Fits,watch,Check,Form.read,no]

namespace Batch
variable (b : Batch k)

/-- Replace the requested output, keeping all previously declared uses. -/
def plan (p : Open.Plan n) : Batch k :=
  { b with output := out k p, uses := p.tests.map (watch k) ++ b.uses }

def project (focus : Ref k) : Batch k :=
  { b with uses := ⟨b.output,.bare focus,0⟩ :: b.uses }

theorem plan_exact (p : Open.Plan n) (le s) :
    (b.plan p).Meets le s ↔ b.Meets le s ∧ Fits s le p := by
  simp only [Meets,plan,List.forall_mem_append,List.forall_mem_map,watch_exact,Fits,
    and_left_comm,and_comm]

theorem project_exact (focus : Ref k) (le s) :
    (b.project focus).Meets le s ↔ b.Meets le s ∧ Receives s le b.output focus := by
  simp only [Meets,project,List.forall_mem_cons,bare_iff,and_left_comm,and_comm]

def block (ds : Block n) : Batch k :=
  { b with rows := (ds.map fun d => (d.slot,out k d.plan)) ++ b.rows,
           uses := (ds.flatMap fun d => d.plan.tests.map (watch k)) ++ b.uses }

def Closed (ds : Block n) (le : Order k) (s : Env (Ref k)) :=
  ∀ d ∈ ds, Fits s le d.plan ∧ ∀ x, (out k d.plan).read s x → s d.slot x

theorem block_exact (ds : Block n) (le s) :
    (b.block ds).Meets le s ↔ b.Meets le s ∧ Closed ds le s := by
  have rows : Satisfies (b.block ds).rows s ↔ Satisfies b.rows s ∧
      ∀ d ∈ ds, ∀ x, (out k d.plan).read s x → s d.slot x := by
    constructor
    · exact fun h => ⟨fun _ _ a => h _ _ (List.mem_append_right _ a),
        fun d a => h _ _ (List.mem_append_left _ (List.mem_map.mpr ⟨d,a,rfl⟩))⟩
    · intro h i f m
      rcases List.mem_append.mp m with m|m
      · obtain ⟨d,a,eq⟩ := List.mem_map.mp m
        cases eq
        exact h.2 d a
      · exact h.1 _ _ m
  rw [Meets,rows]
  simp only [Meets,block,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,
    watch_exact,Closed,Fits,forall_and,and_assoc,and_left_comm,and_comm]

end Batch

/-- A group of mutually visible definitions followed by a plan whose
    unwrapped results flow to a single structural node. -/
def analyze (ns : Nodes n k) (b : Batch k) (ds : Block n) (p : Open.Plan n) (i : Ref k) :
    Problem n k := ⟨ns,((b.block ds).plan p).project i,i⟩

def Typing (ns : Nodes n k) (b : Batch k) (ds : Block n) (p : Open.Plan n) (i : Ref k)
    {S : Type} (s : Env (Ref k)) (m : Graph n S) (v : Ref k → S) :=
  Yulang.RegularNestedModels.Realizes (layout ns) m Structural.rowLe v ∧
  b.Meets (order m v) s ∧ Batch.Closed ds (order m v) s ∧ Fits s (order m v) p ∧
  Receives s (order m v) (out k p) i

theorem analyze_models (ns : Nodes n k) (b : Batch k) (ds : Block n) (p : Open.Plan n)
    (i : Ref k) {S : Type} (s) (m : Graph n S) (v) :
    (analyze ns b ds p i).Models s m v ↔ Typing ns b ds p i s m v := by
  simp only [analyze,Problem.Models,Batch.project_exact,Batch.plan_exact,Batch.block_exact,
    Typing,and_assoc]
  rfl

theorem analyze_exact (ns : Nodes n k) (b : Batch k) (ds : Block n) (p : Open.Plan n)
    (i : Ref k) :
    (∃ a, (analyze ns b ds p i).infer = some a) ↔
      ∃ (S : Type) (m : Graph n S) (v : Ref k → S) (s : Env (Ref k)), Typing ns b ds p i s m v := by
  simp only [Problem.feasible,analyze_models]

end Fresh.Effect.Branch.Regular.Nested
