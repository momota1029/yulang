import Fresh.LinkedStep
import Fresh.LinkedStage

/-!
Dependency-first execution. A frame records a single component, the
schemes actually read from earlier frames, and the resulting exports.
The newest frame is at the front. No re-analysis per imported name.
-/
namespace Fresh.BodySource.Program
open Components Deferred Fresh.Union RecBlock

structure Frame where
  root : Nat
  inputs : Exports
  output : Exports
  deriving Repr

abbrev Cache := List Frame

def read (c : Cache) (j : Nat) := c.findSome? (fun f => f.output.entries.lookup j)

def gather (c : Cache) (ids : List Nat) : Option Exports := do
  let entries ← ids.mapM fun j => (read c j).map (fun f => (j,f))
  return ⟨entries⟩

def order (p : Program) (r : Report) :=
  p.names.mergeSort fun i j => decide (p.rank r.graph i ≤ p.rank r.graph j)

def localExports (p : Program) (r : Report) (root : Nat) : Exports :=
  ⟨tabulate (p.block.ids r.graph root) (form r)⟩

def run (p : Program) (r : Report) : List Nat → Cache → Option Cache
  | [], c => some c
  | i :: rest, c => do
    if (read c i).isSome then p.run r rest c
    else
      let inputs ← gather c (targets r i)
      let output := p.localExports r i
      p.run r rest (⟨i,inputs,output⟩ :: c)

def schedule (p : Program) : Option Cache := do
  let r ← p.resolve
  p.run r (p.order r) []

/-- Each component starts with a cache miss. Its input table is taken
    from the preceding frames and agrees with the source import table.
    A frame can also be certified by an earlier settled snapshot. -/
inductive Built (p : Program) (r : Report) : Cache → Prop where
  | nil : Built p r []
  | push {c i out g} : Built p r c → read c i = none →
      gather c (targets r i) = some (imports r i) →
      p.block.start ⊆ g → g ⊆ p.block.finalGraph → p.inferAt g i = some out →
      Built p r (⟨i,imports r i,out⟩ :: c)

def Complete (p : Program) (r : Report) (c : Cache) :=
  p.Built r c ∧ ∀ j, p.block.Declared j → read c j = some (form r j)

variable {p : Program} {r : Report} {c : Cache} {i j : Nat} {f : Form}

private theorem read_push (c : Cache) (a : Frame) (j) :
    read (a::c) j = (a.output.entries.lookup j).or (read c j) := by
  rw [read,List.findSome?_cons]
  cases a.output.entries.lookup j <;> rfl

private theorem stored (h : p.resolve = some r) {g out} (base : p.block.start ⊆ g)
    (limit : g ⊆ p.block.finalGraph) (ok : p.inferAt g i = some out) (j f) :
    out.entries.lookup j = some f ↔ p.block.Inside i j ∧ f = form r j := by
  obtain ⟨region,rfl⟩ := (infer_at_exact base limit _ _).mp ok
  rw [snapshot_eq region.toStage,resolved_full h]
  exact (tabulate_exact _ _ _ _).trans (and_congr_left fun _ => region.toStage.ids_exact j)

theorem Built.read_sound (h : p.resolve = some r) (built : p.Built r c)
    (ok : read c j = some f) : p.block.Declared j ∧ f = form r j := by
  induction built with
  | nil => contradiction
  | @push c i out g _ _ _ base limit saved ih =>
    rw [read_push] at ok
    change (out.entries.lookup j).or (read c j) = some f at ok
    cases e : out.entries.lookup j with
    | none => rw [e] at ok; exact ih ok
    | some a =>
      rw [e] at ok
      cases ok
      obtain ⟨inside,eq⟩ := (stored h base limit saved _ _).mp e
      exact ⟨inside.1,eq⟩

private theorem gather_eq (c : Cache) (ids : List Nat) (f : Nat → Form)
    (all : ∀ i ∈ ids, read c i = some (f i)) :
    gather c ids = some ⟨tabulate ids f⟩ := by
  suffices ids.mapM (fun i => (read c i).map (fun a => (i,a))) = some (tabulate ids f) by
    simp [gather,this]
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp all
    rw [List.mapM_cons,head,ih tail]
    rfl

private def Covered (p : Program) (r : Report) (rest : List Nat) (c : Cache) :=
  ∀ j, p.block.Declared j → j ∉ rest → read c j = some (form r j)

private theorem finish (h : p.resolve = some r) (xs : List Nat)
    (decl : ∀ i ∈ xs, p.block.Declared i)
    (sorted : xs.Pairwise fun i j => p.rank r.graph i ≤ p.rank r.graph j)
    (built : p.Built r c) (covered : p.Covered r xs c) :
    ∃ result, p.run r xs c = some result ∧ p.Complete r result := by
  induction xs generalizing c with
  | nil => exact ⟨c,rfl,built,fun j d => covered j d (by simp)⟩
  | cons i xs ih =>
    obtain ⟨di,ds⟩ := List.forall_mem_cons.mp decl
    obtain ⟨least,sorted⟩ := List.pairwise_cons.mp sorted
    have previous (j) (d : p.block.Declared j) (absent : j ∉ xs) (ne : j ≠ i) :=
      covered j d (fun m => (List.mem_cons.mp m).elim ne absent)
    cases hit : read c i with
    | some a =>
      have eq := (built.read_sound h hit).2
      rw [run,hit]
      apply ih ds sorted built
      intro j d absent
      by_cases e : j = i
      · subst j; rw [hit,eq]
      · exact previous j d absent e
    | none =>
      have inputs : gather c (targets r i) = some (imports r i) := by
        apply gather_eq
        intro j mem
        obtain ⟨d,lt⟩ := target_before h di mem
        exact previous j d (fun m => Nat.not_le_of_lt lt (least j m))
          (fun e => Nat.lt_irrefl _ (e ▸ lt))
      have region := region_final h di
      have out : p.inferAt r.graph i = some (p.localExports r i) := by
        refine (infer_at_exact region.base region.limit _ _).mpr ⟨region,?_⟩
        rw [snapshot_eq region.toStage,localExports,resolved_full h]
      have next := Built.push built hit inputs region.base region.limit out
      rw [run,hit]
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,inputs,
        Option.bind_eq_bind,Option.bind_some]
      apply ih ds sorted next
      intro j d absent
      rw [read_push]
      change ((p.localExports r i).entries.lookup j).or (read c j) = some (form r j)
      cases s : (p.localExports r i).entries.lookup j with
      | some a =>
        have eq := ((stored h region.base region.limit out _ _).mp s).2
        rw [eq]; rfl
      | none =>
        apply previous j d absent
        rintro rfl
        have yes := (stored h region.base region.limit out j (form r j)).mpr
          ⟨⟨di,.refl,.refl⟩,rfl⟩
        rw [s] at yes
        contradiction

theorem run_complete (h : p.resolve = some r) :
    ∃ c, p.run r (p.order r) [] = some c ∧ p.Complete r c := by
  have mem (j) : j ∈ p.order r ↔ p.block.Declared j :=
    List.mem_mergeSort.trans (p.names_exact j)
  refine finish h _ (fun j m => (mem j).mp m) ?_ .nil
    (fun j d no => False.elim (no ((mem j).mpr d)))
  unfold order
  have sorted := List.pairwise_mergeSort
    (le := fun i j => decide (p.rank r.graph i ≤ p.rank r.graph j))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => Nat.le_total _ _) p.names
  simpa only [decide_eq_true_eq] using sorted

theorem schedule_exact (p : Program) :
    (∃ c, p.schedule = some c) ↔ p.Direct [] := by
  rw [← closed_exact]
  constructor
  · rintro ⟨c,ok⟩
    obtain ⟨r,h,_⟩ := Option.bind_eq_some_iff.mp ok
    exact ((p.resolve_exact _).mp h).2
  · intro closed
    obtain ⟨r,h⟩ := closed.resolved
    obtain ⟨c,ok,_⟩ := run_complete h
    exact ⟨c,Option.bind_eq_some_iff.mpr ⟨r,h,ok⟩⟩

theorem schedule_sound (ok : p.schedule = some c) :
    ∃ r, p.resolve = some r ∧ p.Complete r c := by
  obtain ⟨r,h,run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c',done,complete⟩ := run_complete h
  exact ⟨r,h,Option.some.inj (done.symm.trans run) ▸ complete⟩

/-- Each frame records exactly the generalized external types that may
    replace all nested cross-component derivations for this component. -/
theorem frame_exact (ok : p.schedule = some c) {a} (mem : a ∈ c) (σ) :
    p.Checks a.root σ a.inputs.Binds ↔ ∃ n, p.Checks a.root σ (p.At n) := by
  obtain ⟨r,h,built,all⟩ := schedule_sound ok
  clear ok all
  induction built with
  | nil => contradiction
  | push _ _ _ base limit saved ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · obtain ⟨reg,_⟩ := (infer_at_exact base limit _ _).mp saved
      exact checks_exact h (reg.declared _ .refl) _
    · exact ih old

/-- Restoring source name order yields exactly the fast whole-group
    result, including failure, so later instantiations agree as well. -/
theorem scheduled_infer (p : Program) :
    (p.schedule.bind fun c => gather c p.names) = p.infer := by
  cases ok : p.schedule with
  | none =>
    have fail : ¬ p.Direct [] := fun d => by
      obtain ⟨_,yes⟩ := p.schedule_exact.mpr d
      rw [ok] at yes
      contradiction
    exact ((p.rejection).mpr fail).symm
  | some c =>
    obtain ⟨r,h,_,all⟩ := schedule_sound ok
    rw [infer,h]
    exact gather_eq c _ (form r) (fun j mem => all _ ((p.names_exact j).mp mem))

private theorem frame_output (h : p.resolve = some r) (built : p.Built r c)
    {a} (mem : a ∈ c) (j f) :
    a.output.entries.lookup j = some f ↔ p.block.Inside a.root j ∧ f = form r j := by
  induction built with
  | nil => contradiction
  | push _ _ _ base limit saved ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · exact stored h base limit saved j f
    · exact ih old

/-- The roots represent all components and never repeat one, including
    when two different roots have the same rank. -/
theorem schedule_once (ok : p.schedule = some c) :
    (∀ j, p.block.Declared j → ∃ a ∈ c, p.block.Inside a.root j) ∧
    c.Pairwise (fun a b => ¬ p.block.Inside b.root a.root) := by
  obtain ⟨r,h,built,all⟩ := schedule_sound ok
  constructor
  · intro j dec
    have yes := all j dec
    clear all ok
    induction built with
    | nil => contradiction
    | @push tail i out g _ _ _ base limit saved ih =>
      rw [read_push] at yes
      change (out.entries.lookup j).or (read tail j) = some (form r j) at yes
      cases e : out.entries.lookup j with
      | none =>
        rw [e] at yes
        obtain ⟨a,mem,inside⟩ := ih yes
        exact ⟨a,List.mem_cons_of_mem _ mem,inside⟩
      | some f => exact ⟨_,List.mem_cons_self,((stored h base limit saved _ _).mp e).1⟩
  · clear all ok
    induction built with
    | nil => exact .nil
    | @push tail i out g prev miss _ _ _ _ ih =>
      refine List.pairwise_cons.mpr ⟨?_,ih⟩
      intro a mem inside
      have found := (frame_output h prev mem i (form r i)).mpr ⟨inside,rfl⟩
      have no := List.findSome?_eq_none_iff.mp miss a mem
      rw [found] at no
      contradiction

end Fresh.BodySource.Program
