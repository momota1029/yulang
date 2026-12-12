import Fresh.BodyTyping

/-!
An SCC has a single input group. External declarations already have a
structural type in the enclosing environment. An internal reference
always uses its recursive assumption, even if an import has the same ID.
-/
namespace Fresh.BodySource
open Deferred Components Fresh.Union RecBlock

structure Block where
  registry : Registry
  group : Group
  imports : List (Nat × Symbolic) := []

namespace Block

def rules (p : Block) := constraints p.group
def start (p : Block) := initial p.rules
def finalGraph (p : Block) := regroup p.registry p.rules
def env (p : Block) := p.imports.map Prod.snd
def Declared (p : Block) (i : Nat) := ∃ b, (i,b) ∈ p.group
def Inside (p : Block) (root j : Nat) := p.Declared j ∧
  Walk p.registry p.group root j ∧ Walk p.registry p.group j root

def Scope (p : Block) (root : Nat) (ρ : Assignment) (σ : Assumptions) (lookup : Lookup) :=
  ∀ j, (p.Inside root j → lookup j = some (σ j).ty) ∧
    (¬ p.Inside root j → lookup j = (p.imports.lookup j).map (Symbolic.eval ρ))

def Types (p : Block) (root : Nat) (ρ : Assignment) (σ : Assumptions) :=
  ∃ lookup, p.Scope root ρ σ lookup ∧
    ∀ i b, (i,b) ∈ p.group → p.Inside root i →
      Yields p.registry p.group lookup (σ i).arg b (σ i).out.ty

def Offers (p : Block) (root : Nat) (ρ : Assignment) (q : Goal) :=
  p.Inside root q.1 ∧ ∃ σ, p.Types root ρ σ ∧ Below (σ q.1).ty q.2

def Direct (p : Block) (root : Nat) (ρ : Assignment) (gs : List Goal) :=
  (∃ σ, p.Types root ρ σ) ∧ ∀ q ∈ gs, p.Offers root ρ q

def component (p : Block) (g : Graph) (root : Nat) : Group :=
  p.group.filter fun x => same g root x.1

def ids (p : Block) (g : Graph) (root : Nat) :=
  ((p.component g root).map Prod.fst).eraseDups

def peers (p : Block) (g : Graph) (root i : Nat) :=
  (p.ids g root).filter fun j => decide ((i,j) ∈ g)

def member (p : Block) (g : Graph) (root : Nat) (facts : List Fact) (x : Nat × Body) :
    Option Member := do
  let js := p.peers g root x.1
  let e ← lower p.registry facts (js ++ p.imports.map Prod.fst) x.2
  return ⟨x.1,js,e⟩

def build (p : Block) (g : Graph) (root : Nat) (facts : List Fact) :=
  (p.component g root).mapM (p.member g root facts)

/-- Relate the names of the actual group to positions in the environment
    used by RecBlock. The first match of an import is its named binding. -/
private theorem import_index (ls : List (Nat × Symbolic)) (ρ : Assignment) (j : Nat) :
    (Capture.concrete ρ (ls.map Prod.snd))[(ls.map Prod.fst).idxOf j]? =
      (ls.lookup j).map (Symbolic.eval ρ) := by
  letI : ReflBEq Nat := (inferInstance : LawfulBEq Nat).toReflBEq
  induction ls with
  | nil => simp [Capture.concrete]
  | cons pair ls ih =>
    obtain ⟨i,x⟩ := pair
    by_cases h : i = j
    · subst i
      simp only [Capture.concrete, List.map_cons, List.idxOf_cons, beq_self_eq_true, ↓reduceIte,
        List.lookup_cons, List.getElem?_cons_zero, Option.map_some]
    · simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, h, ↓reduceIte,
        Capture.concrete, List.getElem?_cons_succ, List.lookup_cons,
        show (j == i) = false by simp [Ne.symm h]]
      exact ih

private theorem lookup_index (js : List Nat) (p : Block) (σ : Assumptions) (ρ : Assignment)
    (x : Ty) (j) :
    (x :: (js.map (fun i => (σ i).ty) ++ Capture.concrete ρ p.env))[
      index (js ++ p.imports.map Prod.fst) j]? =
      if j ∈ js then some (σ j).ty else (p.imports.lookup j).map (Symbolic.eval ρ) := by
  rw [index,List.getElem?_cons_succ]
  letI : ReflBEq Nat := (inferInstance : LawfulBEq Nat).toReflBEq
  induction js with
  | nil => exact import_index _ _ _
  | cons i js ih =>
    by_cases h : i = j
    · subst i
      simp only [List.cons_append,List.map_cons,List.idxOf_cons,beq_self_eq_true,↓reduceIte,
        List.getElem?_cons_zero,List.mem_cons,true_or]
    · simp only [List.cons_append,List.map_cons,List.idxOf_cons,beq_iff_eq,h,↓reduceIte,
        List.getElem?_cons_succ,List.mem_cons,Ne.symm h,false_or]
      exact ih

variable {p : Block} {g : Graph} {root : Nat}

structure Stage (p : Block) (g : Graph) (root : Nat) : Prop where
  base : p.start ⊆ g
  ready : Ready p.registry p.rules g root
  limit : g ⊆ p.finalGraph

theorem Stage.part (s : p.Stage g root) (i b) :
    (i,b) ∈ p.component g root ↔ (i,b) ∈ p.group ∧ p.Inside root i := by
  simp only [component,List.mem_filter,Inside,same_at s.base s.ready s.limit]
  exact and_congr_right fun h => (and_iff_right (show p.Declared i from ⟨b,h⟩)).symm

theorem Stage.ids_exact (s : p.Stage g root) (j) :
    j ∈ p.ids g root ↔ p.Inside root j := by
  rw [ids,List.mem_eraseDups,List.mem_map]
  constructor
  · rintro ⟨⟨i,b⟩,mem,rfl⟩
    exact ((s.part _ _).mp mem).2
  · intro h
    obtain ⟨b,hb⟩ := h.1
    exact ⟨(j,b),(s.part _ _).mpr ⟨hb,h⟩,rfl⟩

theorem Stage.peers_exact (s : p.Stage g root) {i b} (mem : (i,b) ∈ p.component g root) (j) :
    j ∈ p.peers g root i ↔ p.Inside root j ∧
      ∃ e, (i,e) ∈ p.group ∧ Ref p.registry p.group e j := by
  have path := ((same_exact _ _ _).mp (List.mem_filter.mp mem).2).1
  simp only [peers,List.mem_filter,decide_eq_true_eq,s.ids_exact,
    edges_at s.base s.ready s.limit path]

private theorem Stage.scope (s : p.Stage g root) (ρ σ) :
    ∃ lookup, p.Scope root ρ σ lookup := by
  refine ⟨fun j => if j ∈ p.ids g root then some (σ j).ty
      else (p.imports.lookup j).map (Symbolic.eval ρ),fun j => ?_⟩
  exact ⟨fun h => ite_eq_left ((s.ids_exact j).mpr h),
    fun h => ite_eq_right (fun mem => h ((s.ids_exact j).mp mem))⟩

private theorem Stage.one (s : p.Stage g root) {i b} (mem : (i,b) ∈ p.component g root) :
    ∃ m, p.member g root (roundFacts p.registry p.rules g) (i,b) = some m ∧ m.id = i ∧
      ∀ ρ σ lookup, p.Scope root ρ σ lookup →
      (Typed p.env [m] ρ σ ↔ Yields p.registry p.group lookup (σ i).arg b (σ i).out.ty) := by
  have site := ((s.part _ _).mp mem).1
  have path := ((same_exact _ _ _).mp (List.mem_filter.mp mem).2).1
  have sub : Deferred.generate i b ⊆ p.rules :=
    fun _ h => List.mem_flatMap.mpr ⟨(i,b),site,h⟩
  let js := p.peers g root i
  obtain ⟨raw,eq,ok⟩ := lower_exact (group := p.group) (settled_body s.base s.ready path sub)
    (js ++ p.imports.map Prod.fst)
  refine ⟨⟨i,js,raw⟩,by simp [member,js] at eq ⊢; simp [eq],rfl,?_⟩
  intro ρ σ lookup scope
  simp only [Typed,List.forall_mem_singleton]
  apply ok
  intro j ref
  rw [lookup_index]
  split
  · rename_i hj
    exact ((scope j).1 ((s.peers_exact mem j).mp hj).1).symm
  · rename_i hj
    exact ((scope j).2 fun h => hj ((s.peers_exact mem j).mpr ⟨h,b,site,ref⟩)).symm

private theorem Stage.many (s : p.Stage g root) (xs : Group)
    (sub : xs ⊆ p.component g root) :
    ∃ ms, xs.mapM (p.member g root (roundFacts p.registry p.rules g)) = some ms ∧
      ms.map Member.id = xs.map Prod.fst ∧
      ∀ ρ σ lookup, p.Scope root ρ σ lookup →
      (Typed p.env ms ρ σ ↔ ∀ z ∈ xs,
        Yields p.registry p.group lookup (σ z.1).arg z.2 (σ z.1).out.ty) := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,fun _ _ _ _ => by simp [Typed]⟩
  | cons x xs ih =>
    obtain ⟨i,b⟩ := x
    obtain ⟨mem,tail⟩ := List.cons_subset.mp sub
    obtain ⟨m,eq,id,ok⟩ := s.one mem
    obtain ⟨ms,more,ids,rest⟩ := ih tail
    refine ⟨m :: ms,by simp [List.mapM_cons,eq,more],by simp [id,ids],?_⟩
    intro ρ σ lookup scope
    rw [List.forall_mem_cons,← ok ρ σ lookup scope,← rest ρ σ lookup scope]
    simp [Typed]

/-- One list of translated members suffices for every outer assignment,
    joint recursive assumption, and instantiation of the exported scheme. -/
def Corresponds (p : Block) (root : Nat) (ms : List Member) :=
  (∀ j, j ∈ ms.map Member.id ↔ p.Inside root j) ∧
  ∀ ρ σ, Typed p.env ms ρ σ ↔ p.Types root ρ σ

theorem Stage.build_exact (s : p.Stage g root) :
    ∃ ms, p.build g root (roundFacts p.registry p.rules g) = some ms ∧
      p.Corresponds root ms := by
  obtain ⟨ms,eq,ids,all⟩ := s.many _ (fun _ h => h)
  refine ⟨ms,eq,?_,?_⟩
  · intro j
    rw [ids,← s.ids_exact,Block.ids,List.mem_eraseDups]
  · intro ρ σ
    constructor
    · intro typed
      obtain ⟨lookup,scope⟩ := s.scope ρ σ
      exact ⟨lookup,scope,fun i b mem inside =>
        (all ρ σ lookup scope).mp typed (i,b) ((s.part i b).mpr ⟨mem,inside⟩)⟩
    · rintro ⟨lookup,scope,typed⟩
      apply (all ρ σ lookup scope).mpr
      rintro ⟨i,b⟩ mem
      obtain ⟨src,inside⟩ := (s.part i b).mp mem
      exact typed i b src inside

theorem Corresponds.admits {ms} (c : p.Corresponds root ms) (ρ gs) :
    (RecBlock.compile p.env ms).Admits ρ gs ↔ p.Direct root ρ gs := by
  simp only [RecBlock.let_exact,RecBlock.Offers,c.1,c.2,Direct,Offers]

/-- Two settled snapshots agree on the actual ordering of the peer
    slots and the generated bodies, including every frozen dot. -/
theorem Stage.build_fixed {h} (s : p.Stage g root) (t : p.Stage h root) :
    p.build g root (roundFacts p.registry p.rules g) =
      p.build h root (roundFacts p.registry p.rules h) := by
  have samePart : p.component g root = p.component h root :=
    List.filter_congr fun x _ => Bool.eq_iff_iff.mpr
      ((same_at s.base s.ready s.limit x.1).trans (same_at t.base t.ready t.limit x.1).symm)
  have change (i b) (mem : (i,b) ∈ p.component g root) :
      p.member g root (roundFacts p.registry p.rules g) (i,b) =
        p.member h root (roundFacts p.registry p.rules h) (i,b) := by
    have mh : (i,b) ∈ p.component h root := samePart ▸ mem
    have src := ((s.part _ _).mp mem).1
    have sub : Deferred.generate i b ⊆ p.rules :=
      fun _ w => List.mem_flatMap.mpr ⟨(i,b),src,w⟩
    have pg := ((same_exact _ _ _).mp (List.mem_filter.mp mem).2).1
    have ph := ((same_exact _ _ _).mp (List.mem_filter.mp mh).2).1
    have fixed : p.peers g root i = p.peers h root i := by
      unfold peers ids
      rw [samePart]
      apply List.filter_congr
      intro j _
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,edges_at s.base s.ready s.limit pg,
        edges_at t.base t.ready t.limit ph]
    simp only [member, fixed, lower_fixed (settled_body s.base s.ready pg sub)
      (settled_body t.base t.ready ph sub)]
  unfold build
  rw [← samePart]
  suffices ∀ xs : Group, xs ⊆ p.component g root →
      xs.mapM (p.member g root (roundFacts p.registry p.rules g)) =
        xs.mapM (p.member h root (roundFacts p.registry p.rules h)) from this _ (fun _ x => x)
  intro xs sub
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,b⟩ := x
    obtain ⟨head,tail⟩ := List.cons_subset.mp sub
    rw [List.mapM_cons,List.mapM_cons,change _ _ head,ih tail]

end Block
end Fresh.BodySource
