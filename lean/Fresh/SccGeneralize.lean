import Fresh.RecBlock
import Fresh.Settlement

/-!
The nominal return rules determine the dependency graph. The structural
bodies are supplied at the resolved-block boundary. Their recursive
references are indexed by the internal targets in declaration order.
-/
namespace Fresh.RecBlock
open Components Deferred Fresh.Union

structure Program where
  registry : Registry
  group : Group
  body : Nat → Raw

namespace Program

def rules (p : Program) := constraints p.group
def names (p : Program) := (p.group.map Prod.fst).eraseDups
def start (p : Program) := initial p.rules
def finalGraph (p : Program) := regroup p.registry p.rules

def ids (p : Program) (g : Graph) (root : Nat) :=
  p.names.filter (same g root)

def members (p : Program) (g : Graph) (root : Nat) : List Member :=
  let xs := p.ids g root
  xs.map fun i => ⟨i, xs.filter (fun j => decide ((i,j) ∈ g)), p.body i⟩

def readyAt (p : Program) (g : Graph) (root : Nat) : Option (List Member) :=
  if root ∈ p.names ∧ canClose p.registry p.rules g root = true then
    some (p.members g root)
  else none

/-- A candidate package only. Scheme.run still requires joint RHS witnesses
    before any member can be used, even when there are no external uses. -/
def prepareAt (p : Program) (g : Graph) (root : Nat) (Δ : List Symbolic) : Option Scheme :=
  (p.readyAt g root).map (compile Δ)

def inferAt (p : Program) (g : Graph) (root : Nat) (Δ : List Symbolic)
    (ρ : Assignment) (rhs : Witness) (uses : List Use) :=
  (p.prepareAt g root Δ).bind fun b => b.run ρ rhs uses

theorem ids_exact (p : Program) (g root i) :
    i ∈ p.ids g root ↔ (∃ body, (i,body) ∈ p.group) ∧ Path g root i ∧ Path g i root := by
  rw [ids, List.mem_filter, same_exact, names, List.mem_eraseDups]
  apply and_congr_left
  intro _
  constructor
  · intro h
    obtain ⟨⟨j,b⟩,mem,e⟩ := List.mem_map.mp h
    change j = i at e
    subst j
    exact ⟨b,mem⟩
  · rintro ⟨b,mem⟩
    exact List.mem_map.mpr ⟨(i,b),mem,rfl⟩

theorem members_exact (p : Program) (g root i) :
    i ∈ (p.members g root).map Member.id ↔
      (∃ body, (i,body) ∈ p.group) ∧ Path g root i ∧ Path g i root := by
  simpa [members, List.map_map, Function.comp_def] using p.ids_exact g root i

theorem prepare_exact (p : Program) (g root Δ s) :
    p.prepareAt g root Δ = some s ↔
      root ∈ p.names ∧ Ready p.registry p.rules g root ∧ s = compile Δ (p.members g root) := by
  simp [prepareAt, readyAt, canClose_exact, and_assoc]
  exact fun _ _ => eq_comm

/-- All entry points into a single component share the same block. -/
theorem same_block (p : Program) {g i j} (hi : i ∈ p.names) (hj : j ∈ p.names)
    (eq : same g i j = true) (Δ) :
    p.prepareAt g i Δ = p.prepareAt g j Δ := by
  obtain ⟨ij,ji⟩ := (same_exact _ _ _).mp eq
  have both (k) : same g i k = same g j k := by
    apply Bool.eq_iff_iff.mpr
    rw [same_exact, same_exact]
    exact ⟨fun h => ⟨ji.trans h.1, h.2.trans ij⟩, fun h => ⟨ij.trans h.1, h.2.trans ji⟩⟩
  have ready : canClose p.registry p.rules g i = canClose p.registry p.rules g j := by
    apply Bool.eq_iff_iff.mpr
    rw [canClose_exact, canClose_exact]
    exact ⟨fun h r m path => h r m (ij.trans path), fun h r m path => h r m (ji.trans path)⟩
  have ms : p.members g i = p.members g j := by
    simp only [members, ids, funext both]
  simp [prepareAt, readyAt, ms, ready, hi, hj]

variable {p : Program} {g h : Graph} {root : Nat}

/-- Stable membership alone is insufficient: the list of recursive
    slots visible in each body must also remain unchanged. -/
theorem members_fixed (base : p.start ⊆ g) (ok : Ready p.registry p.rules g root)
    (grow : g ⊆ h) (limit : h ⊆ p.finalGraph) :
    p.members h root = p.members g root := by
  have eq : p.ids h root = p.ids g root := by
    unfold ids
    exact List.filter_congr fun i _ => component_fixed base ok grow limit i
  unfold members
  rw [eq]
  apply List.map_congr_left
  intro i mem
  have path := ((p.ids_exact g root i).mp mem).2.1
  have fixed : (p.ids g root).filter (fun j => decide ((i,j) ∈ h)) =
      (p.ids g root).filter (fun j => decide ((i,j) ∈ g)) := by
    apply List.filter_congr
    intro j _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun edge => outgoing_fixed base ok path (limit edge), fun edge => grow edge⟩
  simp only [fixed]

theorem stable {Δ s} (base : p.start ⊆ g) (done : p.prepareAt g root Δ = some s)
    (grow : g ⊆ h) (limit : h ⊆ p.finalGraph) :
    p.prepareAt h root Δ = some s ∧
      ∀ ρ rhs uses, p.inferAt h root Δ ρ rhs uses = p.inferAt g root Δ ρ rhs uses := by
  obtain ⟨mem,ok,eq⟩ := (p.prepare_exact _ _ _ _).mp done
  have later := (p.prepare_exact h root Δ s).mpr
    ⟨mem, stays_ready base ok grow limit, by rw [members_fixed base ok grow limit, eq]⟩
  exact ⟨later, fun _ _ _ => by simp only [inferAt, later, done]⟩

/-- The direct judgment quantifies over whole-block typings at the final
    graph, regardless of when the candidate was constructed. -/
def Direct (p : Program) (root : Nat) (Δ : List Symbolic) (ρ : Assignment) (gs : List Goal) :=
  let ms := p.members p.finalGraph root
  (∃ σ, Typed Δ ms ρ σ) ∧ ∀ g ∈ gs, Offers Δ ms ρ g

theorem early_exact {Δ s} (base : p.start ⊆ g) (done : p.prepareAt g root Δ = some s)
    (limit : g ⊆ p.finalGraph) (ρ gs) :
    s.Admits ρ gs ↔ p.Direct root Δ ρ gs := by
  have later := (stable base done limit (fun _ m => m)).1
  rw [((p.prepare_exact _ _ _ _).mp later).2.2]
  exact let_exact _ _ _ _

theorem early_checked_exact (base : p.start ⊆ g) (limit : g ⊆ p.finalGraph)
    (root Δ ρ gs) :
    (∃ s, p.prepareAt g root Δ = some s ∧ s.Admits ρ gs) ↔
      Ready p.registry p.rules g root ∧ root ∈ p.names ∧ p.Direct root Δ ρ gs := by
  constructor
  · rintro ⟨s,done,h⟩
    obtain ⟨mem,ok,_⟩ := (p.prepare_exact _ _ _ _).mp done
    exact ⟨ok,mem,(early_exact base done limit ρ gs).mp h⟩
  · rintro ⟨ok,mem,h⟩
    have done := (p.prepare_exact g root Δ _).mpr ⟨mem,ok,rfl⟩
    exact ⟨_,done,(early_exact base done limit ρ gs).mpr h⟩

/-- A recursive reference is either an ordinary edge (including a
    receiver) or the actual chosen method. No speculative candidate is
    visible in a settled component. -/
theorem peers_exact (base : p.start ⊆ g) (ok : Ready p.registry p.rules g root)
    (limit : g ⊆ p.finalGraph) {m} (mem : m ∈ p.members g root) (j) :
    j ∈ m.peers ↔ j ∈ p.ids g root ∧
      ((m.id,j) ∈ p.start ∨ ∃ src k x, (⟨m.id,.dot src k⟩ : Rule) ∈ p.rules ∧
        Chosen p.registry p.rules src k x j) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  have path := ((p.ids_exact g root i).mp hi).2.1
  simp only [List.mem_filter, decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro edge
    rcases (graph_exact _ _ _ _).mp (limit edge) with old | ⟨src,k,x,site,hx,hm⟩
    · exact .inl old
    obtain ⟨y,u,_,_,choice⟩ := choice_fixed base ok path site
    have owner := choice.2.2.1 x hx j hm
    subst x
    have target := choice.2.1.2 j hm
    subst j
    exact .inr ⟨src,k,y,site,choice⟩
  · rintro (old | ⟨src,k,x,site,hx⟩)
    · exact base old
    · exact outgoing_fixed base ok path ((graph_exact _ _ _ _).mpr
        (.inr ⟨src,k,x,site,hx.1,hx.2.1.1⟩))

/-- Batch entrypoint. Analysis checks all method choices in the input
    group. The structural obligations belong to the requested SCC. -/
def resolved (p : Program) (root : Nat) : Option (List Member) := do
  let report ← analyze p.registry p.group
  if root ∈ p.names then some (p.members report.graph root) else none

def generalize (p : Program) (root : Nat) (Δ : List Symbolic) : Option Scheme :=
  (p.resolved root).map (compile Δ)

theorem resolved_exact (p : Program) (root ms) :
    p.resolved root = some ms ↔
      Valid p.registry p.rules ∧ root ∈ p.names ∧ ms = p.members p.finalGraph root := by
  simp only [resolved, Option.bind_eq_bind, Option.bind_eq_some_iff, analyze_exact]
  constructor
  · rintro ⟨r, ⟨valid,graph,_⟩,h⟩
    split at h
    · rename_i mem
      cases h
      exact ⟨valid,mem,by rw [graph]; rfl⟩
    · contradiction
  · rintro ⟨valid,mem,rfl⟩
    exact ⟨⟨p.finalGraph,inferBounds p.registry p.rules⟩,
      ⟨valid,rfl,rfl⟩,ite_eq_left mem⟩

theorem generalize_exact (p : Program) (root Δ s) :
    p.generalize root Δ = some s ↔
      Valid p.registry p.rules ∧ root ∈ p.names ∧ s = compile Δ (p.members p.finalGraph root) := by
  simp only [generalize, Option.map_eq_some_iff, resolved_exact, and_assoc,
    exists_and_left, exists_eq_left, eq_comm (a := s)]

theorem checked_exact (p : Program) (root Δ ρ gs) :
    (∃ s, p.generalize root Δ = some s ∧ s.Admits ρ gs) ↔
      Valid p.registry p.rules ∧ root ∈ p.names ∧ p.Direct root Δ ρ gs := by
  simp only [generalize_exact, and_assoc, exists_and_left, exists_eq_left, Direct, let_exact]

theorem agrees_with_batch {Δ s} (base : p.start ⊆ g)
    (done : p.prepareAt g root Δ = some s) (limit : g ⊆ p.finalGraph)
    (valid : Valid p.registry p.rules) : p.generalize root Δ = some s := by
  have h := (stable base done limit (fun _ m => m)).1
  obtain ⟨mem,_,eq⟩ := (p.prepare_exact _ _ _ _).mp h
  exact (p.generalize_exact _ _ _).mpr ⟨valid,mem,eq⟩

end Program
end Fresh.RecBlock
