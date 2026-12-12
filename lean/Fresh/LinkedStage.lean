import Fresh.LinkedSolver

/-!
A settled component may export its schemes while other method calls
are still pending. Check declarations for the whole reachable region.
No assumption of successful analysis of the entire group is required.
-/
namespace Fresh.BodySource.Program
open Deferred Fresh.Union Components RecBlock

def snapshot (p : Program) (g : Graph) (root : Nat) : Exports :=
  ⟨tabulate (p.block.ids g root) (form ⟨g,roundFacts p.registry p.block.rules g⟩)⟩

def inferAt (p : Program) (g : Graph) (root : Nat) : Option Exports :=
  if canClose p.registry p.block.rules g root && (reachable g root).all p.block.declared
  then some (p.snapshot g root) else none

def answerAt (p : Program) (g : Graph) (root : Nat) (qs : List Request) :=
  (p.inferAt g root).bind fun e => e.answer qs

def Local (p : Program) (root : Nat) (gs : List Goal) :=
  (∃ s, p.Instance root s) ∧ ∀ q ∈ gs, p.block.Inside root q.1 ∧ p.Offers q.1 q.2

variable {p : Program} {g h : Graph} {i root : Nat} {s : Signature}

/-- A derivation checks all declarations that it can reach. On an
    internal edge keep the context of the enclosing recursive block. -/
theorem Instance.reachable (ok : p.Instance root s) (walk : Walk p.registry p.group root i) :
    p.block.Declared i := by
  let checked := fun j => ∃ r σ n, p.block.Inside r j ∧ p.Checks r σ (p.At n)
  have start {j z} (use : p.Instance j z) : checked j := by
    obtain ⟨n,atJ⟩ := use
    cases n with
    | zero => exact False.elim atJ
    | succ n =>
      obtain ⟨dec,σ,_,bodies⟩ := atJ
      exact ⟨j,σ,n,⟨dec,.refl,.refl⟩,bodies⟩
  have inContext : checked i := by
    induction walk with
    | refl => exact start ok
    | next _ mem ref ih =>
      obtain ⟨r,σ,n,inside,bodies⟩ := ih
      obtain ⟨z,(⟨here,_⟩ | ⟨_,outside⟩)⟩ := (bodies _ _ mem inside).refs _ ref
      · exact ⟨r,σ,n,here,bodies⟩
      · exact start (z := z) ⟨n,outside⟩
  obtain ⟨_,_,_,inside,_⟩ := inContext
  exact inside.1

theorem Region.instance_at (r : p.Region g root) (path : Path g root i) (x) :
    p.Instance i ((form p.full i).specialize x) := by
  rw [← specialize_self]
  refine ⟨p.group.length + 1,r.split (fun _ _ mem w => ?_) path (Nat.lt_succ_of_le (p.rank_le _ _))⟩
  apply model_at r.toStage _ mem w
  cases form p.full i
  · exact .refl _
  · exact Small.sub_any _

theorem form_at (s : p.block.Stage g root) (path : Path g root i) :
    form ⟨g,roundFacts p.registry p.block.rules g⟩ i = form p.full i := by
  let now := headsAt (roundFacts p.registry p.block.rules g) i
  have mem (o) : o ∈ now ↔ o ∈ headsAt p.full.bounds i :=
    (head_mem _ _ _).trans ((bounds_fixed s.base s.ready path o).trans (head_mem _ _ _).symm)
  have blank : now.isEmpty = (headsAt p.full.bounds i).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    rw [List.isEmpty_iff,List.isEmpty_iff]
    have empty {xs ys : List Nat} (sub : xs ⊆ ys) (n : ys = []) : xs = [] := by
      cases xs with
      | nil => rfl
      | cons o os => exact False.elim (List.not_mem_nil (n ▸ sub List.mem_cons_self))
    exact ⟨empty (fun _ m => (mem _).mpr m),empty (fun _ m => (mem _).mp m)⟩
  unfold form
  dsimp only
  rw [show (headsAt (roundFacts p.registry p.block.rules g) i).isEmpty = _ from blank]

theorem snapshot_binds (stage : p.block.Stage g root) (i s) :
    (p.snapshot g root).Binds i s ↔ p.block.Inside root i ∧
      ∃ x, s = (form p.full i).specialize x := by
  simp only [Exports.Binds,snapshot,tabulate_exact,stage.ids_exact]
  have eq (inside : p.block.Inside root i) := form_at stage
    ((paths_at stage.base stage.ready stage.limit .refl i).mpr inside.2.1)
  constructor
  · rintro ⟨_,x,⟨inside,rfl⟩,rfl⟩
    exact ⟨inside,x,by rw [eq inside]⟩
  · rintro ⟨inside,x,rfl⟩
    exact ⟨_,x,⟨inside,eq inside |>.symm⟩,rfl⟩

theorem infer_at_exact (base : p.block.start ⊆ g) (limit : g ⊆ p.block.finalGraph) (root e) :
    p.inferAt g root = some e ↔ p.Region g root ∧ p.snapshot g root = e := by
  have gate : (canClose p.registry p.block.rules g root &&
      (reachable g root).all p.block.declared) = true ↔ p.Region g root := by
    simp only [Bool.and_eq_true,canClose_exact,List.all_eq_true,reach_exact,Block.declared_exact]
    exact ⟨fun ⟨ready,decl⟩ => ⟨⟨base,ready,limit⟩,decl⟩,fun r => ⟨r.ready,r.declared⟩⟩
  unfold inferAt
  rw [← gate]
  split
  · rename_i yes; rw [and_iff_right yes,Option.some.injEq]
  · rename_i no; exact ⟨by intro h; contradiction, fun h => False.elim (no h.1)⟩

theorem Region.admits (r : p.Region g root) (gs) :
    (p.snapshot g root).Admits gs ↔ p.Local root gs := by
  constructor
  · intro all
    refine ⟨⟨_,r.instance_at .refl .any⟩,?_⟩
    intro q mem
    obtain ⟨z,use,sub⟩ := all q mem
    obtain ⟨inside,x,rfl⟩ := (snapshot_binds r.toStage _ _).mp use
    have path := (paths_at r.base r.ready r.limit .refl _).mpr inside.2.1
    exact ⟨inside,_,r.instance_at path x,sub⟩
  · rintro ⟨_,d⟩ q mem
    obtain ⟨inside,z,use,sub⟩ := d q mem
    obtain ⟨x,le⟩ := covers_form (p.full_form _) use
    exact ⟨_,(snapshot_binds r.toStage _ _).mpr ⟨inside,x,rfl⟩,fun a ha => le a (sub a ha)⟩

theorem principal_at (base : p.block.start ⊆ g) (limit : g ⊆ p.block.finalGraph) (root gs) :
    (∃ e, p.inferAt g root = some e ∧ e.Admits gs) ↔
      Ready p.registry p.block.rules g root ∧ p.Local root gs := by
  constructor
  · rintro ⟨e,h,fits⟩
    obtain ⟨r,rfl⟩ := (infer_at_exact base limit _ _).mp h
    exact ⟨r.ready,(r.admits _).mp fits⟩
  · rintro ⟨ready,d⟩
    obtain ⟨z,ok⟩ := d.1
    have r : p.Region g root :=
      ⟨⟨base,ready,limit⟩,fun j path => ok.reachable ((paths_at base ready limit .refl j).mp path)⟩
    exact ⟨_,(infer_at_exact base limit _ _).mpr ⟨r,rfl⟩,(r.admits _).mpr d⟩

theorem snapshot_eq (s : p.block.Stage g root) :
    p.snapshot g root = ⟨tabulate (p.block.ids g root) (form p.full)⟩ := by
  unfold snapshot tabulate
  congr 1
  apply List.map_congr_left
  intro i mem
  have inside := (s.ids_exact _).mp mem
  rw [form_at s ((paths_at s.base s.ready s.limit .refl i).mpr inside.2.1)]

/-- Stability of the actual table, including its order. A new incoming
    method edge cannot force an already exported scheme to be withdrawn. -/
theorem stable (base : p.block.start ⊆ g) (grow : g ⊆ h) (limit : h ⊆ p.block.finalGraph)
    {e} (saved : p.inferAt g root = some e) :
    p.inferAt h root = some e := by
  obtain ⟨r,rfl⟩ := (infer_at_exact base (fun _ x => limit (grow x)) _ _).mp saved
  have s : p.block.Stage h root :=
    ⟨fun _ x => grow (base x),stays_ready base r.ready grow limit,limit⟩
  have part : p.block.component h root = p.block.component g root :=
    List.filter_congr fun _ _ => component_fixed base r.ready grow limit _
  apply (infer_at_exact s.base limit _ _).mpr
  refine ⟨⟨s,?_⟩,?_⟩
  · intro i path
    have walk := (paths_at s.base s.ready s.limit .refl _).mp path
    exact r.declared _ ((paths_at r.base r.ready r.limit .refl _).mpr walk)
  · rw [snapshot_eq s,snapshot_eq r.toStage,Block.ids,part]
    rfl

theorem agrees_with_batch (base : p.block.start ⊆ g) (limit : g ⊆ p.block.finalGraph)
    {e all} (early : p.inferAt g root = some e) (batch : p.infer = some all) (i s) :
    e.Binds i s ↔ p.block.Inside root i ∧ all.Binds i s := by
  obtain ⟨region,rfl⟩ := (infer_at_exact base limit _ _).mp early
  obtain ⟨r,h,rfl⟩ := (p.infer_exact _).mp batch
  rw [snapshot_binds region.toStage,binds_exact,resolved_full h]
  exact and_congr_right fun hi => (and_iff_right hi.1).symm

theorem answer_at_exact (base : p.block.start ⊆ g) (limit : g ⊆ p.block.finalGraph) (root qs) :
    (∃ ss, p.answerAt g root qs = some ss) ↔
      Ready p.registry p.block.rules g root ∧ p.Local root (qs.map goal) := by
  rw [← principal_at base limit]
  simp only [answerAt,Option.bind_eq_some_iff,← Exports.answer_exact,← exists_and_left]
  exact exists_comm

theorem answer_at_sound (base : p.block.start ⊆ g) (limit : g ⊆ p.block.finalGraph)
    {qs ss} (run : p.answerAt g root qs = some ss) : p.Realizes qs ss := by
  obtain ⟨e,h,ok⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨r,rfl⟩ := (infer_at_exact base limit _ _).mp h
  refine Exports.realizes ?_ ok
  intro i s use
  obtain ⟨inside,x,rfl⟩ := (snapshot_binds r.toStage _ _).mp use
  exact r.instance_at ((paths_at r.base r.ready r.limit .refl _).mpr inside.2.1) x

end Fresh.BodySource.Program
