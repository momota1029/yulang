import Goal.SchemeRelabel

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.TypeRelabel

def Perm.id : Perm := ⟨fun n => n,fun n => n,fun _ => rfl,fun _ => rfl⟩

def Perm.then (r s : Perm) : Perm where
  forward := s.forward ∘ r.forward
  backward := r.backward ∘ s.backward
  left := fun i => by simp [s.left,r.left]
  right := fun i => by simp [r.right,s.right]

def exchange (left right x : Nat) : Nat :=
  if x = left then right else if x = right then left else x

theorem exchange_twice (left right x : Nat) : exchange left right (exchange left right x) = x := by
  by_cases equal : left = right
  · subst right
    by_cases h : x=left <;> simp [exchange,h]
  · by_cases h : x=left
    · subst x; simp [exchange,Ne.symm equal]
    · by_cases g : x=right
      · subst x; simp [exchange,h]
      · simp [exchange,h,g]

def Perm.swap (left right : Nat) : Perm :=
  ⟨exchange left right,exchange left right,exchange_twice left right,exchange_twice left right⟩

def packNames (cut : Nat) : List Nat → Perm
  | [] => Perm.id
  | x::tail =>
    let p := packNames cut tail
    let next := cut+tail.length
    if p.forward x < next+1 then p else p.then (Perm.swap (p.forward x) next)

/-- The packing computes an explicit permutation. It fixes the requested
prefix, moves each source name into that prefix plus a bounded fresh
interval, and never uses choice to produce a renaming. -/
theorem pack_names_correct (cut : Nat) (names : List Nat) :
    (∀ k<cut, (packNames cut names).forward k=k) ∧
      ∀ k ∈ names, (packNames cut names).forward k<cut+names.length := by
  induction names with
  | nil => exact ⟨fun _ _ => rfl,by simp⟩
  | cons x tail ih =>
    obtain ⟨keep,bounded⟩ := ih
    let p := packNames cut tail
    let next := cut+tail.length
    change (∀ k<cut,
      (if p.forward x < next+1 then p else p.then (Perm.swap (p.forward x) next)).forward k=k) ∧
        ∀ k ∈ x::tail,
          (if p.forward x < next+1 then p else p.then (Perm.swap (p.forward x) next)).forward k <
            cut+(x::tail).length
    by_cases inside : p.forward x < next+1
    · simp only [ite_eq_left inside]
      refine ⟨keep,?_⟩
      intro y member
      rcases List.mem_cons.mp member with rfl | prior
      · simpa [next,Nat.add_assoc] using inside
      · have old : p.forward y < cut+tail.length := bounded y prior
        simp only [List.length_cons]
        omega
    · simp only [ite_eq_right inside]
      let q := p.then (Perm.swap (p.forward x) next)
      refine ⟨?_,?_⟩
      · intro y preserved
        have small : y<next := by dsimp [next]; omega
        have neq : y ≠ p.forward x := by omega
        have neq' : y ≠ next := by omega
        simp [p,Perm.then,Perm.swap,Function.comp_def,keep y preserved,exchange,neq,neq']
      · intro y member
        rcases List.mem_cons.mp member with rfl | prior
        · simp [Perm.then,Perm.swap,exchange,Function.comp_def,next]
        · have small : p.forward y < next := bounded y prior
          have neq : p.forward y ≠ p.forward x := by omega
          have neq' : p.forward y ≠ next := by omega
          have same : q.forward y = p.forward y := by
            simp [q,Perm.then,Perm.swap,exchange,Function.comp_def,neq,neq']
          change q.forward y<cut+(x::tail).length
          rw [same,List.length_cons]
          dsimp [next] at small
          omega

theorem compress (cut : Nat) (names : List Nat) :
    ∃ perm : Perm, (∀ k<cut, perm.forward k=k) ∧
      ∀ k ∈ names, perm.forward k<cut+names.length :=
  ⟨packNames cut names,pack_names_correct cut names⟩

def diagonal (p : Perm) : Relabel := ⟨p,p⟩

@[simp] theorem diagonal_label (p : Perm) : (diagonal p).label = p := rfl

@[simp] theorem diagonal_family (p : Perm) : (diagonal p).family = p := rfl

mutual
  /-- Use one bound for both namespaces without identifying the namespaces.
  Each original occurrence contributes at most one numeric name. -/
  def names {α : Type} : {p : Polarity} → Ty α p → List Nat
    | _,.nominal f => [f]
    | _,.arrow a b => names a ++ names b
    | _,.union a b => names a ++ names b
    | _,.inter a b => names a ++ names b
    | _,.record fs => rowNames fs
    | _,_ => []
  termination_by structural _ t => t

  def rowNames {α : Type} : {p : Polarity} → RecordTy α p → List Nat
    | _,.nil => []
    | _,.cons l t fs => l::(names t++rowNames fs)
  termination_by structural _ fs => fs
end

theorem names_relabel {α : Type} {p : Polarity} (t : Ty α p) (r : Perm) :
    names (relabelTy (diagonal r) t) = (names t).map r.forward := by
  apply Ty.rec
    (motive_1 := fun _ t => names (relabelTy (diagonal r) t) = (names t).map r.forward)
    (motive_2 := fun _ fs => rowNames (relabelRow (diagonal r) fs) = (rowNames fs).map r.forward) (t := t)
  all_goals intros
  all_goals simp [names,rowNames,relabelTy,relabelRow, *]

theorem names_le_nodes {α : Type} {p : Polarity} (t : Ty α p) :
    (names t).length ≤ GroundCheck.nodeCount t := by
  apply Ty.rec
    (motive_1 := fun _ t => (names t).length ≤ GroundCheck.nodeCount t)
    (motive_2 := fun _ fs => (rowNames fs).length ≤ GroundCheck.fieldCount fs) (t := t)
  all_goals intros
  all_goals simp [names,rowNames,GroundCheck.nodeCount,GroundCheck.fieldCount] <;> omega

private def Fixed (r : Perm) (ls : List Nat) : Prop :=
  ∀ i ∈ ls, r.forward i = i

private theorem Fixed.left {r : Perm} {l t : List Nat} (h : Fixed r (l++t)) : Fixed r l :=
  fun i inside => h i (List.mem_append_left _ inside)

private theorem Fixed.right {r : Perm} {l t : List Nat} (h : Fixed r (l++t)) : Fixed r t :=
  fun i inside => h i (List.mem_append_right _ inside)

theorem ty_fixed {α : Type} {p : Polarity} (t : Ty α p) (r : Perm)
    (stable : ∀ i ∈ names t, r.forward i = i) : relabelTy (diagonal r) t = t := by
  revert stable
  apply Ty.rec
    (motive_1 := fun _ t => Fixed r (names t) → relabelTy (diagonal r) t = t)
    (motive_2 := fun _ fs => Fixed r (rowNames fs) → relabelRow (diagonal r) fs = fs) (t := t)
  all_goals try (intros; rfl)
  case nominal =>
    intro _ i fixed
    have stays := fixed i List.mem_cons_self
    simp [relabelTy,diagonal,stays]
  case arrow =>
    intro p a b left right stable
    simp [relabelTy,left stable.left,right stable.right]
  case union =>
    intro a b left right stable
    simp [relabelTy,left stable.left,right stable.right]
  case inter =>
    intro a b left right stable
    simp [relabelTy,left stable.left,right stable.right]
  case record =>
    intro p fs ih stable
    rw [relabelTy,ih stable]
  case cons =>
    intro p key t rest left right stable
    have keySame := stable key List.mem_cons_self
    have tailStable : Fixed r (names t++rowNames rest) :=
      fun i used => stable i (List.mem_cons_of_mem _ used)
    simp [relabelRow,keySame,left tailStable.left,right tailStable.right]

def boundNames {α : Type} : Bound α → List Nat
  | .subtype a b => names a++names b
  | .accepts a b => names a++names b

def schemeNames (s : Scheme) : List Nat :=
  names s.body++s.bounds.flatMap boundNames

theorem scheme_fixed (s : Scheme) (p : Perm)
    (preserve : ∀ i ∈ schemeNames s, p.forward i=i) :
    relabelScheme (diagonal p) s = s := by
  have boundFixed : ∀ b ∈ s.bounds, relabelBound (diagonal p) b = b := by
    intro b h
    have stable : Fixed p (boundNames b) := fun k hk =>
      preserve k (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,h,hk⟩))
    cases b <;> simp only [relabelBound,ty_fixed _ p stable.left,ty_fixed _ p stable.right]
  have bounds := List.map_congr_left (l := s.bounds) (g := id) boundFixed
  rw [List.map_id] at bounds
  have body := ty_fixed s.body p (fun i h => preserve i (List.mem_append_left _ h))
  cases s
  simp_all [relabelScheme]

def assignmentNames {n : Nat} (a : Lexical.Assignment n) : List Nat :=
  (List.finRange n).flatMap fun i => names (a .demand i)++names (a .producer i)

theorem mem_assignment_names {n : Nat} (a : Lexical.Assignment n) (p : Polarity) (i : Fin n)
    {k : Nat} (seen : k ∈ names (a p i)) : k ∈ assignmentNames a := by
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  cases p with
  | producer => exact List.mem_append_right _ seen
  | demand => exact List.mem_append_left _ seen

def Model (s : Scheme) (a : Lexical.Assignment s.parameters) : Prop :=
  Intro.Compatible a ∧ ∀ b ∈ s.bounds, Apply.Holds a b

/-- The numeric alphabet of every finite model can be bounded in terms of
the preserved source prefix and its total number of name occurrences,
without increasing any assigned type's number of nodes. This is not a
bound on how large a satisfying type must be. -/
theorem compress_models (s : Scheme) (a : Lexical.Assignment s.parameters) (cut : Nat)
    (source : ∀ k ∈ schemeNames s, k<cut) (known : Model s a) :
    ∃ b : Lexical.Assignment s.parameters, Model s b ∧
      (∀ p i, GroundCheck.nodeCount (b p i) = GroundCheck.nodeCount (a p i)) ∧
      ∀ p i k, k ∈ names (b p i) → k < cut+(assignmentNames a).length := by
  obtain ⟨p,keep,bounded⟩ := compress cut (assignmentNames a)
  let r := diagonal p
  let b := relabelAssignment r a
  have same : relabelScheme r s = s := scheme_fixed s p (fun k h => keep k (source k h))
  have valid : Model (relabelScheme r s) b := by
    refine ⟨fun i => (coherence_iff r (a .demand i) (a .producer i)).mpr (known.1 i),?_⟩
    intro edge member
    obtain ⟨old,h,rfl⟩ := List.mem_map.mp member
    exact (bound_iff r a old).mpr (known.2 old h)
  refine ⟨b,?_,fun polarity i => relabel_nodeCount r (a polarity i),?_⟩
  · have edges : (relabelScheme r s).bounds = s.bounds := by
      cases s with
      | mk n bs t =>
        simp [relabelScheme] at same
        exact same.1
    exact ⟨valid.1,fun edge h => valid.2 edge (by rw [edges]; exact h)⟩
  · intro polarity i k represented
    change k ∈ names (relabelTy r (a polarity i)) at represented
    rw [names_relabel] at represented
    obtain ⟨old,h,rfl⟩ := List.mem_map.mp represented
    exact bounded old (mem_assignment_names a polarity i h)

private theorem flatLength_le {α β : Type} (items : List α) (f : α → List β) (bound : Nat)
    (count : ∀ x ∈ items, (f x).length ≤ bound) :
    (items.flatMap f).length ≤ items.length * bound := by
  induction items with
  | nil => simp
  | cons h t ih =>
    have first := count h List.mem_cons_self
    have rest := ih (fun x hx => count x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem assignment_names_le {n : Nat} (a : Lexical.Assignment n) (cap : Nat)
    (sizes : ∀ p i, GroundCheck.nodeCount (a p i) ≤ cap) :
    (assignmentNames a).length ≤ n*(2*cap) := by
  unfold assignmentNames
  apply Nat.le_trans (flatLength_le _ _ (2*cap) ?_)
  · simp
  · intro i _
    have d := Nat.le_trans (names_le_nodes (a .demand i)) (sizes .demand i)
    have p := Nat.le_trans (names_le_nodes (a .producer i)) (sizes .producer i)
    simp only [List.length_append]
    omega

def sourceCut (s : Scheme) : Nat :=
  (schemeNames s).foldl (fun bigger i => max bigger (i+1)) 0

theorem sourceCut_covers (s : Scheme) (k : Nat) (seen : k ∈ schemeNames s) :
    k < sourceCut s := by
  have lower (items : List Nat) (initial : Nat) :
      initial ≤ items.foldl (fun bigger i => max bigger (i+1)) initial := by
    induction items generalizing initial with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      exact Nat.le_trans (Nat.le_max_left _ _) (ih (max initial (x+1)))
  have tracks (items : List Nat) (initial : Nat) (present : k ∈ items) :
      k < items.foldl (fun bigger i => max bigger (i+1)) initial := by
    induction items generalizing initial with
    | nil => simp at present
    | cons x xs ih =>
      rcases List.mem_cons.mp present with rfl | rest
      · have hit := Nat.le_trans (Nat.le_max_right initial (k+1)) (lower xs (max initial (k+1)))
        change k < xs.foldl (fun bigger i => max bigger (i+1)) (max initial (k+1))
        omega
      · exact ih (max initial (x+1)) rest
  exact tracks (schemeNames s) 0 seen

/-- An assumed node bound makes the name alphabet finite using only the
authored scheme and that bound, not the choice of the original witness. -/
theorem bounded_names_model (s : Scheme) (a : Lexical.Assignment s.parameters) (cap : Nat)
    (known : Model s a) (sizes : ∀ p i, GroundCheck.nodeCount (a p i) ≤ cap) :
    ∃ b : Lexical.Assignment s.parameters, Model s b ∧
      (∀ p i, GroundCheck.nodeCount (b p i) ≤ cap) ∧
      ∀ p i k, k ∈ names (b p i) → k < sourceCut s+s.parameters*(2*cap) := by
  obtain ⟨b,valid,equal,lex⟩ :=
    compress_models s a (sourceCut s) (sourceCut_covers s) known
  refine ⟨b,valid,fun p i => by rw [equal p i]; exact sizes p i,?_⟩
  intro p i k used
  exact Nat.lt_of_lt_of_le (lex p i k used) (Nat.add_le_add_left (assignment_names_le a cap sizes) _)

#print axioms compress
#print axioms names_le_nodes
#print axioms scheme_fixed
#print axioms compress_models
#print axioms bounded_names_model
end Yulang.Goal.TypeRelabel
