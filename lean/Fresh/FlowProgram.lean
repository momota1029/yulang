import Fresh.FlowBatch
import Fresh.WordControl

/-! Replace the copy column of every generalized interval in the same
    pipeline that emits the executable. Rejecting a component still
    stops inference immediately. Work counts include the failing group. -/
namespace Fresh.FlowProgram
open Interval.UnionFlow
open Interval.UnionFlow.Returns (Catalog)
open WordProgram (volume width width_bound)
open FlowBatch (rounds crossing)

def group (ds : Catalog) (d : Returns.Defs) (prev : Returns.Bank) (ids : List Nat) :
    Option Returns.Bank × Nat :=
  let g := Returns.system ds d ids prev
  let s := FlowBatch.solve atoms g (ids.map fun i => (d i).param)
  let next := if s.rows.check g then
      some fun i => if i ∈ ids then some ((d i).body.place.kind,
        fun j => FlowBatch.scheme s (d i).param ((d i).body.place.atPort j)) else prev i
    else none
  (next,FlowBatch.charged s)

theorem same_group (ds d prev ids) :
    (group ds d prev ids).1 = (Returns.checkGroup ds d prev ids).1 := by
  simp only [group,Returns.checkGroup,FlowBatch.projected,FlowBatch.checked]

theorem group_bound (ds d prev ids) :
    let g := Returns.system ds d ids prev
    (group ds d prev ids).2 ≤ atoms.length * weight g +
      (ids.length + (rounds ids.length + 7) * g.edges.length) := by
  have h := FlowBatch.total atoms (Returns.system ds d ids prev) (ids.map fun i => (d i).param)
  rw [List.length_map] at h
  exact h

def infer (ds : Catalog) (d : Returns.Defs) (prev : Returns.Bank) : Groups → Option Returns.Bank × Nat
  | [] => (some prev,0)
  | ids::rest =>
    let (out,n) := group ds d prev ids
    match out with
    | none => (none,n)
    | some b =>
      let (bank,k) := infer ds d b rest
      (bank,n+k)

theorem same_inference (ds d prev gs) :
    (infer ds d prev gs).1 = Returns.infer ds d prev gs := by
  induction gs generalizing prev with
  | nil => rfl
  | cons ids rest ih =>
    simp only [infer,Returns.infer,Returns.inferGroup,same_group]
    cases (Returns.checkGroup ds d prev ids).1 <;> simp only [Option.bind,ih]

theorem monotone {x y} (le : x ≤ y) : rounds x ≤ rounds y := by
  unfold rounds FlowBatch.passes
  omega

theorem bounded (ds d prev gs w) (limit : ∀ g ∈ gs, g.length ≤ w) :
    (infer ds d prev gs).2 ≤ (volume ds d prev gs).cap (rounds w + 7) := by
  induction gs generalizing prev with
  | nil => exact Nat.zero_le _
  | cons ids rest ih =>
    have bound := group_bound ds d prev ids
    have mul := Nat.mul_le_mul_right (Returns.system ds d ids prev).edges.length
      (Nat.add_le_add_right (monotone (limit ids (.head _))) 7)
    simp only [infer,same_group,WordProgram.volume]
    cases (Returns.checkGroup ds d prev ids).1 with
    | none =>
      simp only [WordProgram.Volume.cap,Nat.add_zero]
      omega
    | some next =>
      have cost := ih next (fun g h => limit g (.tail _ h))
      simp only [WordProgram.Volume.cap,Nat.mul_add] at cost ⊢
      omega

/-- Count only edges between distinct components, keeping multiplicity.
    Like volume this is a specification of the bound, not compiler work. -/
def external (ds : Catalog) (d : Returns.Defs) (prev : Returns.Bank) : Groups → Nat
  | [] => 0
  | ids::rest =>
    let g := Returns.system ds d ids prev
    crossing g.edges + match (Returns.checkGroup ds d prev ids).1 with
      | none => 0
      | some b => external ds d b rest

theorem reduced (ds d prev gs w) (limit : ∀ g ∈ gs, g.length ≤ w) :
    (infer ds d prev gs).2 ≤ (volume ds d prev gs).cap 9 +
      FlowBatch.passes w * external ds d prev gs := by
  induction gs generalizing prev with
  | nil => exact Nat.zero_le _
  | cons ids rest ih =>
    let g := Returns.system ds d ids prev
    have bound : (group ds d prev ids).2 ≤ atoms.length * weight g +
        (ids.length + 9*g.edges.length + FlowBatch.passes ids.length * crossing g.edges) := by
      have h := FlowBatch.total_reduced atoms g (ids.map fun i => (d i).param)
      rw [List.length_map] at h
      exact h
    have le := limit ids (.head _)
    have mul := Nat.mul_le_mul_right (crossing g.edges)
      (show FlowBatch.passes ids.length ≤ FlowBatch.passes w by unfold FlowBatch.passes; omega)
    simp only [g] at bound mul
    simp only [infer,same_group,WordProgram.volume,external]
    cases (Returns.checkGroup ds d prev ids).1 with
    | none =>
      simp only [WordProgram.Volume.cap,Nat.add_zero]
      omega
    | some next =>
      have cost := ih next (fun g h => limit g (.tail _ h))
      simp only [WordProgram.Volume.cap,Nat.mul_add] at cost ⊢
      omega

def analyze (m : Returns.Module) : Option Returns.Bank × Nat :=
  if m.deps.closed then infer m.catalog m.defs Returns.empty m.groups else (none,0)

theorem analyzed (m) : (analyze m).1 = Returns.analyze m := by
  unfold analyze Returns.analyze
  split
  · exact same_inference ..
  rfl

def limit (m : Returns.Module) :=
  let v := volume m.catalog m.defs Returns.empty m.groups
  let k := width m.groups
  min (v.cap (rounds k + 7))
    (v.cap 9 + FlowBatch.passes k * external m.catalog m.defs Returns.empty m.groups)

theorem work (m) : (analyze m).2 ≤ limit m := by
  unfold analyze
  split
  · exact Nat.le_min.mpr ⟨bounded _ _ _ _ _ (width_bound _),reduced _ _ _ _ _ (width_bound _)⟩
  exact Nat.zero_le _

variable {n : Nat} (p : Returns.Program n)

def resolve : Option Returns.Module :=
  p.resolve.bind fun c =>
    let q := p.lower c
    q.discover.map q.lower

abbrev Output := Option WordProgram.File × Nat

def emit (m : Returns.Module) (finish : Returns.Bank → Option Returns.Image) : Output :=
  let (s,k) := analyze m
  ((s.bind finish).map WordProgram.build,k)

def compile : Output :=
  match resolve p with
  | none => (none,0)
  | some m => emit m (fun b => some (Returns.build m b))

def boot (jobs : List Nat) : Output :=
  match resolve p with
  | none => (none,0)
  | some m =>
    if decide (0 ∉ jobs) && Capture.check m jobs &&
        m.names.all (fun i => Returns.Cells.calls jobs (m.defs i).body) then
      emit m (Returns.Cells.finish m jobs)
    else (none,0)

theorem compiled : (compile p).1 = WordProgram.compile p := by
  simp only [compile,resolve,WordProgram.compile,Returns.Program.compile,Returns.Heads.Source.compile]
  cases p.resolve with
  | none => rfl
  | some c =>
    simp only [Option.bind_some]
    cases (p.lower c).discover with
    | none => rfl
    | some h =>
      simp only [Option.map_some,Option.bind_some,emit,analyzed,Returns.compile]
      cases Returns.analyze ((p.lower c).lower h) <;> rfl

theorem initialized (jobs) : (boot p jobs).1 = WordProgram.boot p jobs := by
  simp only [boot,resolve,WordProgram.boot,Returns.Program.boot,Returns.Cells.compile]
  cases p.resolve with
  | none => rfl
  | some c =>
    simp only [Option.bind_some]
    cases (p.lower c).discover with
    | none => rfl
    | some h =>
      simp only [Option.map_some,Option.bind_some,Returns.Cells.prepare]
      split
      · simp only [emit,analyzed]
      · rfl

theorem costs (jobs) :
    (boot p jobs).2 ≤ (compile p).2 ∧ (compile p).2 ≤ ((resolve p).map limit).getD 0 := by
  unfold compile boot
  cases resolve p with
  | none => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | some m =>
    refine ⟨?_,work m⟩
    dsimp only
    split
    · exact Nat.le_refl _
    exact Nat.zero_le _

def Budget (c : Tail.Choices n) (h : Returns.Heads.Env) (file : WordProgram.File) (k : Nat) :=
  let s := p.lower c
  let q := s.problem
  (p.routes.roots.map fun r => (p.routes.scan r).pops).sum +
    (q.run.pops + q.run.probes) + k + WordProgram.count file ≤
    (p.routes.roots.length + p.routes.graph.length) +
    (q.seeds.length + q.edges.length +
      (2 * Returns.Heads.sources q.edges + 3 * (Returns.Heads.weight q.seeds +
        Returns.Heads.destinations q.edges))) +
    limit (s.lower h) + s.limit h

theorem charged {file} (ok : (compile p).1 = some file) :
    ∃ c h, p.Selected c ∧ Returns.Heads.Least (p.lower c).Rules h ∧
      Budget p c h file (compile p).2 := by
  rw [compiled] at ok
  obtain ⟨raw,built,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨c,chosen,_⟩ := (p.built _).mp built
  have proof := p.end_to_end.inferred c chosen
  obtain ⟨_,_,h,least,small⟩ := proof.output raw built
  have run : resolve p = some ((p.lower c).lower h) := by
    rw [resolve,(p.resolved _).mpr chosen,Option.bind_some]
    simp only [((p.lower c).canonical h).mpr least,Option.map_some]
  have cost := (costs p []).2
  rw [run] at cost
  refine ⟨c,h,chosen,least,?_⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (p.end_to_end.visits c chosen)
    (Nat.add_le_add proof.cost.1 proof.cost.2)) cost) (Nat.le_trans (WordProgram.compact raw) small)

structure Verified (out : Output) (startup : List Nat → Output) : Prop where
  control : WordControl.Verified p out.1
  program : WordProgram.Verified p out.1 (fun jobs => (startup jobs).1)
  interval : ∀ jobs, (startup jobs).2 ≤ out.2 ∧ out.2 ≤ ((resolve p).map limit).getD 0
  budget : ∀ file, out.1 = some file →
    ∃ c h, p.Selected c ∧ Returns.Heads.Least (p.lower c).Rules h ∧ Budget p c h file out.2

theorem end_to_end : Verified p (compile p) (boot p) where
  control := by rw [compiled]; exact WordControl.end_to_end p
  program := by simp only [compiled,initialized]; exact WordProgram.end_to_end p
  interval := costs p
  budget := fun _ => charged p

end Fresh.FlowProgram
