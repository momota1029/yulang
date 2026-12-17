import Yulang.CallbackStep

/-!
Sparse observations for Graph::scan_arrows and Graph::interface. Field
identifiers are shared by the three field tables. A present empty product
is distinct from an absent product. Each lookup uses the first binding.
Value roots and the solved fields are inputs. Missing roots denote the
identity. If there are no product bounds, neither roots nor before edges
are needed for this projection.
-/
namespace Yulang.PortProjection

open BoundaryShape (Arrow Port)
open BoundaryCut (Rows row)
open ReachCertificate (Reaches)

abbrev Links := List (Nat × Nat)

structure Tables where
  count : Nat
  arrows : List (Nat × Arrow)
  products : List (Nat × Links)
  required : Rows
  optional : Rows
  lists : Links
  variants : Links
  roots : Links
  before : Rows
  bounds : Rows

/-- One expansion per fresh predecessor. The finite cover consists of
the root and every destination in the before table, including duplicates. -/
private def walk (before : Rows) : Nat → List Nat → List Nat → List Nat
  | 0, seen, _ => seen
  | n + 1, seen, pending =>
    match pending.filter (fun j => !seen.contains j) with
    | [] => seen
    | i :: rest => walk before n (i :: seen) ((row before i).reverse ++ rest)

def visit (before : Rows) (root : Nat) : List Nat :=
  (walk before ((before.flatMap Prod.snd).length + 1) [] [root]).reverse

private def cover (before : Rows) (root : Nat) := root :: before.flatMap Prod.snd

variable {before : Rows} {root i j : Nat}

private theorem covered (h : Reaches (row before) [root] j) : j ∈ cover before root := by
  cases h with
  | seed mem => simp [cover, List.mem_singleton.mp mem]
  | @step i _ _ edge =>
    unfold row at edge
    cases found : before.lookup i with
    | none => simp [found] at edge
    | some xs =>
      obtain ⟨a, b, eq, _⟩ := List.lookup_eq_some_iff.mp found
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨(i, xs), List.mem_iff_append.mpr ⟨a, b, eq⟩, by simpa [found] using edge⟩))

private structure Work (before : Rows) (root : Nat) (seen pending : List Nat) : Prop where
  fresh : seen.Nodup
  valid : ∀ i ∈ seen ++ pending, Reaches (row before) [root] i
  start : root ∈ seen ++ pending
  step : ∀ i ∈ seen, ∀ j ∈ row before i, j ∈ seen ++ pending

variable {seen pending : List Nat}

private theorem Work.done (h : Work before root seen pending) (finished : pending ⊆ seen) :
    ∀ j, j ∈ seen ↔ Reaches (row before) [root] j := by
  have keep {i : Nat} (mem : i ∈ seen ++ pending) : i ∈ seen :=
    (List.mem_append.mp mem).elim id (fun x => finished x)
  refine fun j => ⟨fun m => h.valid _ (List.mem_append_left _ m), ?_⟩
  intro path
  induction path with
  | seed mem => exact List.mem_singleton.mp mem ▸ keep h.start
  | step _ edge ih => exact keep (h.step _ ih _ edge)

private theorem Work.advance (h : Work before root seen pending) {rest : List Nat}
    (split : pending.filter (fun j => !seen.contains j) = i :: rest) :
    Work before root (i :: seen) ((row before i).reverse ++ rest) := by
  have selected (j : Nat) : j ∈ i :: rest ↔ j ∈ pending ∧ j ∉ seen := by
    rw [← split]
    simp
  have hit := (selected i).mp (by simp)
  have reached := h.valid i (List.mem_append_right _ hit.1)
  have keep {j : Nat} (mem : j ∈ seen ++ pending) :
      j ∈ (i :: seen) ++ ((row before i).reverse ++ rest) := by
    by_cases old : j ∈ seen
    · simp [old]
    have fresh := (selected j).mpr ⟨(List.mem_append.mp mem).resolve_left old, old⟩
    rcases List.mem_cons.mp fresh with rfl | present <;> simp_all only
      [List.mem_append, List.mem_cons, true_or, or_true]
  refine ⟨List.nodup_cons.mpr ⟨hit.2, h.fresh⟩, ?_, keep h.start, ?_⟩
  · intro j mem
    simp only [List.mem_append, List.mem_cons, List.mem_reverse] at mem
    rcases mem with (rfl | old) | edge | later
    · exact reached
    · exact h.valid _ (List.mem_append_left _ old)
    · exact .step reached edge
    · exact h.valid _ (List.mem_append_right _ ((selected j).mp (by simp [later])).1)
  · intro k mem j edge
    rcases List.mem_cons.mp mem with rfl | old
    · simp [edge]
    · exact keep (h.step k old j edge)

private theorem walk_spec (fuel : Nat) (h : Work before root seen pending)
    (enough : (cover before root).length ≤ seen.length + fuel) :
    ∀ j, j ∈ walk before fuel seen pending ↔ Reaches (row before) [root] j := by
  induction fuel generalizing seen pending with
  | zero =>
    apply h.done
    intro j mem
    by_cases missing : j ∈ seen
    · exact missing
    have nd := List.nodup_cons.mpr ⟨missing, h.fresh⟩
    have longer := nd.length_le_of_subset (l₂ := cover before root) (by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | old
      · exact covered (h.valid _ (List.mem_append_right _ mem))
      · exact covered (h.valid _ (List.mem_append_left _ old)))
    simp only [List.length_cons] at longer
    omega
  | succ n ih =>
    rw [walk]
    cases split : pending.filter (fun j => !seen.contains j) with
    | nil =>
      apply h.done
      intro j mem
      by_cases missing : j ∈ seen
      · exact missing
      have present : j ∈ pending.filter (fun j => !seen.contains j) := by simp [mem, missing]
      rw [split] at present
      exact (List.not_mem_nil present).elim
    | cons i rest => exact ih (h.advance split) (by simp; omega)

theorem visit_exact (before : Rows) (root j : Nat) :
    j ∈ visit before root ↔ Reaches (row before) [root] j := by
  rw [visit, List.mem_reverse]
  apply walk_spec
  · exact ⟨by simp, fun _ mem => .seed mem, by simp, by simp⟩
  · simp [cover]

def leaf (g : Tables) (i : Nat) : Bool :=
  (g.arrows.lookup i).isNone && (g.products.lookup i).isNone &&
    (g.lists.lookup i).isNone && (g.variants.lookup i).isNone

def valueRoot (g : Tables) (i : Nat) := (g.roots.lookup i).getD i

def fieldOpen (g : Tables) (i key : Nat) :=
  (row g.required i).contains key || (row g.optional i).contains key

def extra (g : Tables) (i : Nat) : List Nat :=
  if g.bounds.isEmpty || !leaf g i then []
  else (visit g.before (valueRoot g i)).flatMap (row g.bounds)

def port (g : Tables) (i : Nat) : Port :=
  let fields := g.products.lookup i
  (g.arrows.lookup i,
   fields.map (List.map Prod.snd),
   ((fields.getD []).filter fun p => fieldOpen g i p.1).map Prod.snd,
   ((g.lists.lookup i).or (g.variants.lookup i)).toList,
   extra g i)

def project (g : Tables) : List Port := (List.range g.count).map (port g)

variable {g : Tables}

theorem length_project (g : Tables) : (project g).length = g.count := by
  simp [project]

theorem get_project (h : i < g.count) : (project g)[i]? = some (port g i) := by
  rw [project, List.getElem?_map, List.getElem?_range h]
  rfl

theorem arrow_exact (h : i < g.count) :
    BoundaryShape.arrowAt (project g) i = g.arrows.lookup i := by
  rw [BoundaryShape.arrowAt, get_project h]
  rfl

theorem fields_exact (g : Tables) (i : Nat) :
    (port g i).2.1 = (g.products.lookup i).map (List.map Prod.snd) := rfl

theorem exposed_exact (g : Tables) (i j : Nat) :
    j ∈ (port g i).2.2.1 ↔
      ∃ key, (key, j) ∈ (g.products.lookup i).getD [] ∧
        (key ∈ row g.required i ∨ key ∈ row g.optional i) := by
  simp [port, List.mem_map, fieldOpen]

theorem child_exact (g : Tables) (i j : Nat) :
    j ∈ (port g i).2.2.2.1 ↔
      g.lists.lookup i = some j ∨ (g.lists.lookup i = none ∧ g.variants.lookup i = some j) := by
  simp only [port, Option.mem_toList]
  cases g.lists.lookup i <;> simp

theorem bounds_exact (g : Tables) (i j : Nat) :
    j ∈ (port g i).2.2.2.2 ↔ leaf g i = true ∧
      ∃ k, Reaches (row g.before) [valueRoot g i] k ∧ j ∈ row g.bounds k := by
  simp only [port, extra]
  cases empty : g.bounds with
  | nil => simp [row]
  | cons k rest => cases leaf g i <;> simp [List.mem_flatMap, visit_exact]

theorem structured_exact (h : i < g.count) :
    CallbackStep.Structured (project g) i ↔ leaf g i = false := by
  rw [CallbackStep.Structured, get_project h]
  unfold port leaf
  cases g.arrows.lookup i <;> cases g.products.lookup i <;>
    cases g.lists.lookup i <;> cases g.variants.lookup i <;> simp

/-- Value scans choose the product before looking for a list or variant. -/
def ValueStep (g : Tables) (follow : Bool) (i j : Nat) : Prop :=
  match g.arrows.lookup i with
  | some a => follow = true ∧ j = a.2.1
  | none =>
    match g.products.lookup i with
    | some fields => ∃ key, (key, j) ∈ fields
    | none => ((g.lists.lookup i).or (g.variants.lookup i)) = some j

theorem value_exact (h : i < g.count) (follow : Bool) (j : Nat) :
    BoundaryShape.ValueEdge (project g) follow i j ↔ ValueStep g follow i j := by
  rw [BoundaryShape.ValueEdge, get_project h]
  unfold port ValueStep
  cases g.arrows.lookup i <;> cases g.products.lookup i <;> simp [Option.mem_toList]

/-- Interface scans choose a list or variant before looking for a product.
At a negative product, only required or optional fields are exposed.
Positive leaves inherit bounds along before edges from the solved root. -/
def InterfaceStep (g : Tables) (s t : BoundaryShape.Position) : Prop :=
  match g.arrows.lookup s.1 with
  | some a => t = (a.1, !s.2) ∨ t = (a.2.1, s.2)
  | none =>
    match (g.lists.lookup s.1).or (g.variants.lookup s.1) with
    | some child => t.1 = child ∧ t.2 = s.2
    | none =>
      match g.products.lookup s.1 with
      | some fields =>
        (∃ key, (key, t.1) ∈ fields ∧
          (s.2 = true ∨ key ∈ row g.required s.1 ∨ key ∈ row g.optional s.1)) ∧ t.2 = s.2
      | none => s.2 = true ∧ t.2 = true ∧
          ∃ k, Reaches (row g.before) [valueRoot g s.1] k ∧ t.1 ∈ row g.bounds k

theorem interface_exact {s : BoundaryShape.Position} (h : s.1 < g.count)
    (t : BoundaryShape.Position) :
    BoundaryShape.InterfaceEdge (project g) s t ↔ InterfaceStep g s t := by
  rw [BoundaryShape.InterfaceEdge, get_project h]
  unfold port InterfaceStep
  cases a : g.arrows.lookup s.1 with
  | some a => rfl
  | none =>
    cases child : (g.lists.lookup s.1).or (g.variants.lookup s.1) with
    | some c => simp
    | none =>
      cases fields : g.products.lookup s.1 with
      | some fs => cases pos : s.2 <;> simp [fieldOpen]
      | none =>
        obtain ⟨ls, vs⟩ := Option.or_eq_none_iff.mp child
        have exactBounds := bounds_exact g s.1 t.1
        simpa [port, leaf, a, ls, vs, fields] using
          (and_congr_right (a := s.2 = true) fun _ =>
            and_comm.trans (and_congr_right (a := t.2 = true) fun _ => exactBounds))

end Yulang.PortProjection
