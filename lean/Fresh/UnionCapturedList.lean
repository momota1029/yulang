import Fresh.UnionCapture
import Fresh.UnionIndexBinding

/-! One type-only declaration per captured list. Its argument must be
    an integer. The result is bounded below by every initialized element,
    including those never selected by a particular caller. -/
namespace Fresh.Interval.UnionFlow.Captured
open Specialize Capture

/-- Dense function ids, followed by initializers and then the type-only
    readers. Each span names initializer ids. Aliases use the same reader. -/
structure Layout where
  functions : Nat
  cells : Nat
  ranges : Array ListSpan
  deriving Repr

def Layout.limit (p : Layout) := p.functions + p.cells
def Layout.jobs (p : Layout) := List.range' p.functions p.cells
def Layout.lookup (p : Layout) (i : Nat) : Option ListSpan :=
  if i < p.limit then none else p.ranges[i - p.limit]?

def Layout.Valid (p : Layout) :=
  0 < p.functions ∧ ∀ r ∈ p.ranges, r.slots ⊆ p.jobs

def Layout.check (p : Layout) :=
  decide (0 < p.functions) && p.ranges.all fun r =>
    decide (r.count = 0 ∨ (p.functions ≤ r.start ∧ r.start + r.count ≤ p.limit))

theorem Layout.job (p : Layout) (i) :
    i ∈ p.jobs ↔ p.functions ≤ i ∧ i < p.limit := by
  simp [jobs,limit,List.mem_range'_1]

theorem Layout.checked (p : Layout) : p.check = true ↔ p.Valid := by
  simp only [check,Valid,Bool.and_eq_true,decide_eq_true_eq,Array.all_eq_true_iff_forall_mem]
  apply and_congr_right'
  constructor
  · intro h r mem i hi
    rw [ListSpan.slots,List.mem_range'_1] at hi
    rw [job]
    rcases h r mem with zero|⟨lo,up⟩
    · rw [zero,Nat.add_zero] at hi
      exact False.elim ((Nat.not_lt_of_ge hi.1) hi.2)
    exact ⟨Nat.le_trans lo hi.1,Nat.lt_of_lt_of_le hi.2 up⟩
  · intro h r mem
    have ok := h r mem
    have incl (j) (lo : r.start ≤ j) (lt : j < r.start + r.count) :=
      (p.job j).mp (ok (List.mem_range'_1.mpr ⟨lo,lt⟩))
    by_cases empty : r.count = 0
    · exact .inl empty
    have head := incl r.start (Nat.le_refl _) (by omega)
    have last := incl (r.start + r.count - 1) (by omega) (by omega)
    exact .inr ⟨head.1,by omega⟩

/-- Cover contributes constraints only. No summary body will be present
    in the stored image. Slots 0, 1 and 2 are private to this component. -/
def reader (r : ListSpan) : Def :=
  ⟨0,.cover 1 (r.slots.map fun j => ⟨j,2,true⟩) (.index 1 ⟨0,0⟩ (.read 0))⟩

def Layout.physical (p : Layout) (d : Defs) : Module :=
  ⟨List.range p.limit,d⟩

def Layout.expand (p : Layout) (d : Defs) : Module :=
  ⟨List.range (p.limit + p.ranges.size),fun i =>
    match p.lookup i with
    | none => d i
    | some r => reader r⟩

variable {p : Layout} {d : Defs} {i j : Nat} {r : ListSpan} {b : Bank}

theorem before (h : i < p.limit) : p.lookup i = none := by simp [Layout.lookup,h]

theorem ordinary (hi : i ∈ (p.expand d).names) (miss : p.lookup i = none) : i < p.limit := by
  simp only [Layout.expand,List.mem_range] at hi
  unfold Layout.lookup at miss
  split at miss
  · assumption
  next ge =>
    have lt : i - p.limit < p.ranges.size := by omega
    rw [getElem?_pos p.ranges _ lt] at miss
    contradiction

theorem mapped (ok : p.Valid) (found : p.lookup i = some r) :
    r.slots ⊆ p.jobs ∧ (p.expand d).defs i = reader r := by
  refine ⟨ok.2 r ?_,by simp [Layout.expand,found]⟩
  unfold Layout.lookup at found
  split at found
  · contradiction
  exact Array.mem_of_getElem? found

theorem targets (r) : (reader r).body.targets = r.slots := by
  simp [reader,Expr.targets,List.map_map,Function.comp_def]

theorem constraints (use s r) :
    Typed use s [(reader r).param] (reader r).body ↔
      Sub (s 0) (atom .int) ∧ ∀ j ∈ r.slots, s 2 .bool ∧ use j (s 2) (s 1) := by
  simp only [reader,Typed,Expr.slot,List.forall_mem_map,ArmUse.Check]
  simp [ListSpan.Fits,ListSpan.slots,Sub]

theorem target {m : Module} (e : (i,j) ∈ m.deps.graph) : j ∈ (m.defs i).body.targets := by
  obtain ⟨call,h,pair⟩ := List.mem_map.mp e
  obtain ⟨src,_,calls⟩ := List.mem_flatMap.mp h
  obtain ⟨dest,mem,rfl⟩ := List.mem_map.mp calls
  cases pair
  exact mem

theorem first_edge {m : Module} (p : Components.Path m.deps.graph i j) :
    i = j ∨ ∃ k ∈ (m.defs i).body.targets, Components.Path m.deps.graph k j := by
  induction p with
  | refl => exact .inl rfl
  | next prev e hyp =>
    rcases hyp with eq|⟨k,mem,path⟩
    · subst i
      exact .inr ⟨_,target e,.refl⟩
    exact .inr ⟨k,mem,.next path e⟩

theorem job_acyclic {m : Module} {jobs} (ord : Capture.Ordered m jobs) (mem : j ∈ jobs)
    (toJob : (i,j) ∈ m.deps.graph) : ¬ Components.Path m.deps.graph j i := by
  induction jobs with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨_,ready,later⟩ := ord
    rcases List.mem_cons.mp mem with rfl|inRest
    · intro h
      rcases first_edge h with eq|⟨k,mem,path⟩
      · subst i
        exact ready _ (target toJob) _ (.head _) .refl
      exact ready _ mem _ (.head _) (.next path toJob)
    · exact ih later inRest

theorem read_sub {u v u' v'} (offered : read b i u v) (input : Sub u' u) (output : Sub v v') :
    read b i u' v' := by
  obtain ⟨q,hit,hi,lo,copy⟩ := offered
  exact ⟨q,hit,fun a m => hi a (input a m),fun a m => output a (lo a m),
    fun c a m => output a (copy c a (input a m))⟩

/-- A summary has no recursive peers. A path back through even one
    element would contradict that element's own initialization order. -/
theorem isolated (ok : p.Valid) (order : Capture.Ordered (p.expand d) p.jobs)
    (found : p.lookup i = some r) (hi : i ∈ (p.expand d).names) :
    (∀ j ∈ r.slots, j ∉ (p.expand d).deps.members i) ∧
    (∀ j ∈ (p.expand d).deps.members i, i = j) := by
  obtain ⟨subset,eq⟩ := mapped (d := d) ok found
  have no (j) (mem : j ∈ r.slots) : ¬ Components.Path (p.expand d).deps.graph j i :=
    job_acyclic order (subset mem) (Capture.edge hi (by rw [eq,targets]; exact mem))
  refine ⟨fun j mem inGroup => no j mem (((p.expand d).deps.members_exact ..).mp inGroup).2.2,?_⟩
  intro j inGroup
  obtain ⟨_,there,back⟩ := ((p.expand d).deps.members_exact ..).mp inGroup
  rcases first_edge there with eq'|⟨k,mem,path⟩
  · exact eq'
  rw [eq,targets] at mem
  exact False.elim (no k mem (path.trans back))

def Monotone (rel : Accept) :=
  ∀ i a u a' u', rel i a u → Sub a' a → Sub u u' → rel i a' u'

theorem read_mono (b) : Monotone (read b) := fun _ _ _ _ _ => read_sub

theorem reader_group (ok : p.Valid) (order : Capture.Ordered (p.expand d) p.jobs)
    (found : p.lookup i = some r) (hi : i ∈ (p.expand d).names)
    {rel} (weaken : Monotone rel) (a u) :
    (∃ s, GroupTyped (p.expand d).defs ((p.expand d).deps.members i) rel s ∧
      Sub a (s ((p.expand d).defs i).param) ∧ Sub (s ((p.expand d).defs i).body.slot) u) ↔
    Sub a (atom .int) ∧ ∀ j ∈ r.slots, rel j (atom .bool) u := by
  have eq := (mapped (d := d) ok found).2
  obtain ⟨outside,only⟩ := isolated ok order found hi
  constructor
  · rintro ⟨s,typed,arg,out⟩
    have body := typed i (Scc.Program.self hi)
    rw [eq] at body arg out
    obtain ⟨limit,calls⟩ := (constraints ..).mp body
    refine ⟨fun k h => limit k (arg k h),?_⟩
    intro j mem
    obtain ⟨bit,call⟩ := calls j mem
    rw [localUse,ite_eq_right (outside j mem)] at call
    exact weaken _ _ _ _ _ call (by intro k e; cases e; exact bit) out
  · rintro ⟨limit,calls⟩
    let s : Env Base := fun k => if k = 0 then a else if k = 1 then u else atom .bool
    refine ⟨s,?_,by rw [eq]; exact fun _ => id,by rw [eq]; exact fun _ => id⟩
    intro j mem
    have same := only j mem
    subst j
    rw [eq,constraints]
    refine ⟨limit,fun j mem => ⟨rfl,?_⟩⟩
    rw [localUse,ite_eq_right (outside j mem)]
    exact calls j mem

/-- The single imported signature is exact for *every* input and output
    bound. Its element constraints do not depend on how often it is used. -/
theorem reader_exact (ok : p.Valid) (order : Capture.Ordered (p.expand d) p.jobs)
    (found : p.lookup i = some r) (hi : i ∈ (p.expand d).names)
    (sol : (p.expand d).Solution (read b)) (a u) :
    read b i a u ↔ Sub a (atom .int) ∧ ∀ j ∈ r.slots, read b j (atom .bool) u := by
  rw [(sol i hi).2]
  exact reader_group ok order found hi (read_mono b) a u

/-- Independent rule for a read-only captured list. One type is the
    least common upper bound for all elements and governs every call.
    It remains a lower bound on the invariant argument, not a point
    annotation on the constructed list. -/
def IndexRule (rel : Accept) (i : Nat) (r : ListSpan) :=
  ∃ lower, (∀ u, (∀ j ∈ r.slots, rel j (atom .bool) u) ↔ Sub lower u) ∧
    ∀ a u, rel i a u ↔ Sub a (atom .int) ∧ Sub lower u

/-- Reads across arbitrary callers and aliases share one invariant
    argument. The lower bound is a witness when all uses admit it. -/
theorem shared {rel} (rule : IndexRule rel i r) (uses : List (Ty Base)) :
    (∀ u ∈ uses, rel i (atom .int) u) ↔
      ∃ center, (∀ j ∈ r.slots, rel j (atom .bool) center) ∧
        ∀ u ∈ uses, Sub center u := by
  obtain ⟨lo,least,atUse⟩ := rule
  constructor
  · intro h
    exact ⟨lo,(least lo).mpr (fun _ => id),fun u m => ((atUse _ _).mp (h u m)).2⟩
  · rintro ⟨center,values,upper⟩ u mem
    exact (atUse _ _).mpr ⟨fun _ => id,fun k e => upper u mem k ((least center).mp values k e)⟩

theorem index_rule (wf : p.Valid) (order : Capture.Ordered (p.expand d) p.jobs)
    (found : p.lookup i = some r) (hi : i ∈ (p.expand d).names)
    (sol : (p.expand d).Solution (read b))
    (init : ∀ j ∈ p.jobs, ∃ u, read b j (atom .bool) u) :
    IndexRule (read b) i r := by
  let covers (u) := ∀ j ∈ r.slots, read b j (atom .bool) u
  let lo : Ty Base := fun k => ∀ u, covers u → u k
  have bound : covers lo := by
    intro j mem
    obtain ⟨_,q,hit,allowed,_,_⟩ := init j ((mapped (d := d) wf found).1 mem)
    have offered (u) (hu : covers u) : q.Offers (atom .bool) u := by
      obtain ⟨q',eq,o⟩ := hu j mem
      cases Option.some.inj (eq.symm.trans hit)
      exact o
    exact ⟨q,hit,allowed,fun k hk u hu => (offered u hu).2.1 k hk,
      fun c k hk u hu => (offered u hu).2.2 c k hk⟩
  have iff (u) : covers u ↔ Sub lo u :=
    ⟨fun h k hk => hk u h,fun upper j mem => read_sub (bound j mem) (fun _ => id) upper⟩
  exact ⟨lo,iff,fun a u => (reader_exact wf order found hi sol a u).trans
    (and_congr_right' (iff u))⟩

structure Rules (p : Layout) (d : Defs) (rel : Accept) : Prop where
  weaken : Monotone rel
  init : ∀ j ∈ p.jobs, ∃ u, rel j (atom .bool) u
  function : ∀ i ∈ (p.expand d).names, p.lookup i = none → (p.expand d).Law rel i
  index : ∀ i ∈ (p.expand d).names, ∀ r, p.lookup i = some r → IndexRule rel i r

theorem Rules.solution {rel} (rules : Rules p d rel) (wf : p.Valid)
    (order : Capture.Ordered (p.expand d) p.jobs) : (p.expand d).Solution rel := by
  intro i hi
  cases found : p.lookup i with
  | none => exact rules.function i hi found
  | some r =>
    obtain ⟨lo,least,rule⟩ := rules.index i hi r found
    have exactGroup := reader_group wf order found hi rules.weaken
    constructor
    · obtain ⟨s,group,_⟩ := (exactGroup (atom .int) lo).mpr
        ⟨fun _ => id,(least lo).mpr (fun _ => id)⟩
      exact ⟨s,group⟩
    · intro a u
      rw [rule,exactGroup,least]

end Fresh.Interval.UnionFlow.Captured
