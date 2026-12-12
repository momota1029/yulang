import Fresh.BodyBlock
import Fresh.BlockSolver

/-!
Run nominal discovery, freeze each selected method at the source site,
and solve the structural SCC generated from those very bodies.
-/
namespace Fresh.BodySource.Block
open Components Deferred Fresh.Union RecBlock

def declared (p : Block) (root : Nat) := p.group.any fun x => x.1 == root

def resolve (p : Block) (root : Nat) : Option (List Member) := do
  let r ← analyze p.registry p.group
  if p.declared root then p.build r.graph root r.bounds else none

def resolveAt (p : Block) (g : Graph) (root : Nat) : Option (List Member) :=
  if p.declared root && canClose p.registry p.rules g root then
    p.build g root (roundFacts p.registry p.rules g)
  else none

def inferScc (p : Block) (root : Nat) (ρ : Assignment) :=
  (p.resolve root).bind fun ms => inferBlock p.env ms ρ

def inferSccAt (p : Block) (g : Graph) (root : Nat) (ρ : Assignment) :=
  (p.resolveAt g root).bind fun ms => inferBlock p.env ms ρ

def answer (p : Block) (root : Nat) (ρ : Assignment) (qs : List Request) :=
  (p.resolve root).bind fun ms => realize p.env ms ρ qs

def answerAt (p : Block) (g : Graph) (root : Nat) (ρ : Assignment) (qs : List Request) :=
  (p.resolveAt g root).bind fun ms => realize p.env ms ρ qs

theorem declared_exact (p : Block) (root) : p.declared root = true ↔ p.Declared root := by
  simp [declared,Declared,List.any_eq_true]

variable {p : Block} {root : Nat} {g h : Graph}

private structure Resolution (p : Block) (root : Nat) (result : Option (List Member))
    (required : Prop) : Prop where
  success : (∃ ms, result = some ms) ↔ required
  correct : ∀ ms, result = some ms → p.Corresponds root ms

private theorem final_stage (valid : Valid p.registry p.rules) (root) :
    p.Stage p.finalGraph root := by
  have h : analyze p.registry p.group =
      some ⟨p.finalGraph,inferBounds p.registry p.rules⟩ :=
    (analyze_exact _ _ _).mpr ⟨valid,rfl,rfl⟩
  exact ⟨(regroup_stable _ _).1,(canClose_exact _ _ _ _).mp (final_ready h root),fun _ x => x⟩

theorem resolve_exact (p : Block) (root ms) :
    p.resolve root = some ms ↔ Valid p.registry p.rules ∧ p.Declared root ∧
      p.build p.finalGraph root (inferBounds p.registry p.rules) = some ms := by
  simp only [resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,analyze_exact]
  constructor
  · rintro ⟨r,⟨valid,hg,hb⟩,ok⟩
    split at ok
    · rename_i mem
      rw [hg,hb] at ok
      exact ⟨valid,(p.declared_exact _).mp mem,ok⟩
    · contradiction
  · rintro ⟨valid,mem,ok⟩
    exact ⟨⟨p.finalGraph,inferBounds p.registry p.rules⟩,⟨valid,rfl,rfl⟩,by rw [ite_eq_left ((p.declared_exact root).mpr mem)]; exact ok⟩

private theorem batch (p : Block) (root) :
    p.Resolution root (p.resolve root) (Valid p.registry p.rules ∧ p.Declared root) := by
  constructor
  · constructor
    · rintro ⟨ms,h⟩
      obtain ⟨valid,mem,_⟩ := (p.resolve_exact root ms).mp h
      exact ⟨valid,mem⟩
    · rintro ⟨valid,mem⟩
      obtain ⟨ms,h,_⟩ := (final_stage valid root).build_exact
      exact ⟨ms,(p.resolve_exact root ms).mpr ⟨valid,mem,h⟩⟩
  · intro ms h
    obtain ⟨valid,_,eq⟩ := (p.resolve_exact root ms).mp h
    obtain ⟨ls,e,c⟩ := (final_stage valid root).build_exact
    have same : ls = ms := Option.some.inj (e.symm.trans eq)
    exact same ▸ c

private theorem early (base : p.start ⊆ g) (limit : g ⊆ p.finalGraph) (root) :
    p.Resolution root (p.resolveAt g root)
      (Ready p.registry p.rules g root ∧ p.Declared root) := by
  unfold resolveAt
  split
  · rename_i cond
    obtain ⟨mem,ready⟩ := Bool.and_eq_true_iff.mp cond
    have s : p.Stage g root := ⟨base,(canClose_exact _ _ _ _).mp ready,limit⟩
    obtain ⟨ms,h,c⟩ := s.build_exact
    exact ⟨⟨fun _ => ⟨s.ready,(p.declared_exact _).mp mem⟩,fun _ => ⟨ms,h⟩⟩,
      fun _ eq => Option.some.inj (h.symm.trans eq) ▸ c⟩
  · rename_i no
    simp only [Bool.and_eq_true,declared_exact,canClose_exact] at no
    exact ⟨⟨by rintro ⟨_,h⟩; contradiction,fun h => False.elim (no h.symm)⟩,by intros; contradiction⟩

theorem generated {ms} (h : p.resolve root = some ms) : p.Corresponds root ms :=
  (p.batch root).correct ms h

theorem generated_at (base : p.start ⊆ g) (limit : g ⊆ p.finalGraph)
    {ms} (h : p.resolveAt g root = some ms) : p.Corresponds root ms :=
  (early base limit root).correct ms h

variable {picked : Option (List Member)} {required : Prop}

private theorem Resolution.exists_iff (r : p.Resolution root picked required) (P : List Member → Prop)
    (Q : Prop) (eq : ∀ ms, p.Corresponds root ms → (P ms ↔ Q)) :
    (∃ ms, picked = some ms ∧ P ms) ↔ required ∧ Q := by
  constructor
  · rintro ⟨ms,h,ok⟩
    exact ⟨r.success.mp ⟨ms,h⟩,(eq _ (r.correct _ h)).mp ok⟩
  · rintro ⟨ready,q⟩
    obtain ⟨ms,h⟩ := r.success.mpr ready
    exact ⟨ms,h,(eq _ (r.correct _ h)).mpr q⟩

private theorem Resolution.run (r : p.Resolution root picked required) (ρ gs) :
    (∃ s, (picked.bind fun ms => inferBlock p.env ms ρ) = some s ∧ s.Admits ρ gs) ↔
      required ∧ p.Direct root ρ gs := by
  rw [← r.exists_iff (fun ms => (RecBlock.compile p.env ms).Admits ρ gs)
    (p.Direct root ρ gs) (fun _ c => c.admits _ _)]
  constructor
  · rintro ⟨s,h,a⟩
    obtain ⟨ms,hm,he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,rfl⟩ := (infer_block_exact _ _ _ _).mp he
    exact ⟨ms,hm,a⟩
  · rintro ⟨ms,hm,a⟩
    exact ⟨_,Option.bind_eq_some_iff.mpr ⟨ms,hm,(infer_block_exact _ _ _ _).mpr
      ⟨((let_exact _ _ _ _).mp a).1,rfl⟩⟩,a⟩

private theorem Resolution.answers (r : p.Resolution root picked required) (ρ qs) :
    (∃ ts, (picked.bind fun ms => realize p.env ms ρ qs) = some ts) ↔
      required ∧ p.Direct root ρ (qs.map goal) := by
  rw [← r.exists_iff (fun ms => ∃ ts, realize p.env ms ρ qs = some ts)
    (p.Direct root ρ (qs.map goal)) (fun _ c => (realize_exact _ _ _ _).trans (c.admits _ _))]
  simp only [Option.bind_eq_some_iff,← exists_and_left]
  exact exists_comm

theorem infer_exact (p : Block) (root ρ s) :
    p.inferScc root ρ = some s ↔
      (∃ ms, p.resolve root = some ms ∧ s = RecBlock.compile p.env ms) ∧
        ∃ σ, p.Types root ρ σ := by
  constructor
  · intro h
    obtain ⟨ms,hm,he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨σ,typed⟩,eq⟩ := (infer_block_exact _ _ _ _).mp he
    exact ⟨⟨ms,hm,eq⟩,σ,((generated hm).2 ρ σ).mp typed⟩
  · rintro ⟨⟨ms,hm,rfl⟩,σ,typed⟩
    exact Option.bind_eq_some_iff.mpr ⟨ms,hm,(infer_block_exact _ _ _ _).mpr
      ⟨⟨σ,((generated hm).2 ρ σ).mpr typed⟩,rfl⟩⟩

theorem principal (p : Block) (root ρ gs) :
    (∃ s, p.inferScc root ρ = some s ∧ s.Admits ρ gs) ↔
      ValidGroup p.registry p.group ∧ p.Declared root ∧ p.Direct root ρ gs := by
  rw [← valid_exact, ← and_assoc]
  exact (p.batch root).run ρ gs

theorem rejection (p : Block) (root ρ) :
    p.inferScc root ρ = none ↔
      ¬ (ValidGroup p.registry p.group ∧ p.Declared root ∧ ∃ σ, p.Types root ρ σ) := by
  rw [← valid_exact, ← Option.not_isSome_iff_eq_none, Option.isSome_iff_exists, ← and_assoc]
  change _ ↔ ¬ ((Valid p.registry p.rules ∧ p.Declared root) ∧ _)
  rw [← (p.batch root).success]
  simp only [infer_exact,exists_and_right]
  simp [← exists_and_left,exists_comm]

theorem answer_exact (p : Block) (root ρ qs) :
    (∃ ts, p.answer root ρ qs = some ts) ↔
      ValidGroup p.registry p.group ∧ p.Declared root ∧ p.Direct root ρ (qs.map goal) := by
  rw [← valid_exact, ← and_assoc]
  exact (p.batch root).answers ρ qs

/-- For the actual result of the solver, retain the order of the original
    use sites and exhibit a source typing at each inferred signature. -/
theorem answer_sound {ρ qs ts} (h : p.answer root ρ qs = some ts) :
    Capture.Fits ts (qs.map (fun q => q.2.ty)) ∧
      p.Direct root ρ ((qs.map Prod.fst).zip ts) := by
  obtain ⟨ms,hm,run⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rhs,us,checked,ids,fits⟩ := replay run
  refine ⟨fits,((generated hm).admits _ _).mp ?_⟩
  have len : (qs.map Prod.fst).length = ts.length := by
    have length {xs ys} (h : Capture.Fits xs ys) : xs.length = ys.length := by
      induction h <;> simp_all
    simpa using (length fits).symm
  refine ⟨rhs,us,ts,checked,?_,?_⟩
  · rw [List.map_fst_zip (by omega)]
    exact ids
  · rw [List.map_snd_zip (by omega)]
    clear h run checked fits len
    induction ts with
    | nil => exact .nil
    | cons t ts ih => exact .cons (.refl _) ih

theorem principal_at (base : p.start ⊆ g) (limit : g ⊆ p.finalGraph) (root ρ gs) :
    (∃ s, p.inferSccAt g root ρ = some s ∧ s.Admits ρ gs) ↔
      Ready p.registry p.rules g root ∧ p.Declared root ∧ p.Direct root ρ gs := by
  rw [← and_assoc]
  exact (early base limit root).run ρ gs

theorem answer_at_exact (base : p.start ⊆ g) (limit : g ⊆ p.finalGraph) (root ρ qs) :
    (∃ ts, p.answerAt g root ρ qs = some ts) ↔
      Ready p.registry p.rules g root ∧ p.Declared root ∧ p.Direct root ρ (qs.map goal) := by
  rw [← and_assoc]
  exact (early base limit root).answers ρ qs

theorem stable (s : p.Stage g root) (grow : g ⊆ h) (limit : h ⊆ p.finalGraph) (ρ qs) :
    p.inferSccAt h root ρ = p.inferSccAt g root ρ ∧
    p.answerAt h root ρ qs = p.answerAt g root ρ qs := by
  have t : p.Stage h root :=
    ⟨fun _ e => grow (s.base e),stays_ready s.base s.ready grow limit,limit⟩
  have eq : p.resolveAt h root = p.resolveAt g root := by
    simp only [resolveAt, (canClose_exact _ _ _ _).mpr s.ready,
      (canClose_exact _ _ _ _).mpr t.ready,t.build_fixed s]
  simp only [inferSccAt,answerAt,eq,and_self]

theorem agrees_with_batch (s : p.Stage g root) (valid : Valid p.registry p.rules) :
    p.resolveAt g root = p.resolve root := by
  have h : analyze p.registry p.group =
      some ⟨p.finalGraph,inferBounds p.registry p.rules⟩ :=
    (analyze_exact _ _ _).mpr ⟨valid,rfl,rfl⟩
  simp only [resolveAt,resolve,h,(canClose_exact _ _ _ _).mpr s.ready,
    Bool.and_true,s.build_fixed (final_stage valid root)]
  rfl

end Fresh.BodySource.Block
