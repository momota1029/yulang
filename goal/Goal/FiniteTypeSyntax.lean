import Goal.FiniteNames
import Goal.ArrowOrderExact
import Goal.Apply
import Goal.DemandContainment
import Goal.ExactRecord
import Goal.SharedFields
import Goal.GraphDemandStructure
import Goal.CloseWrittenType
import Goal.PolarView

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FiniteTypeSyntax

open TypeRelabel GroundCheck

def cross {α β γ : Type} (f : α → β → γ) (l : List α) (r : List β) : List γ :=
  l.flatMap fun x => r.map (f x)

theorem cross_mem {α β γ : Type} (f : α → β → γ)
    {xs : List α} {ys : List β} {x : α} {y : β} (sx : x ∈ xs) (sy : y ∈ ys) :
    f x y ∈ cross f xs ys :=
  List.mem_flatMap.mpr ⟨x,sx,List.mem_map.mpr ⟨y,sy,rfl⟩⟩

def atoms (K : Nat) (p : Polarity) : List (Ty Empty p) :=
  [.any,.never,.int,.bool,.unit] ++ (List.range K).map Ty.nominal

mutual
  /-- Enumerate finite pure syntax by exact node count. All recursive
  branches split the remaining node budget, including record spines. -/
  def types (K : Nat) : (size : Nat) → (p : Polarity) → List (Ty Empty p)
    | 0,_ => []
    | n+1,p =>
      (if n=0 then atoms K p else []) ++
      (rows K n p).map Ty.record ++
      (List.finRange (n+1)).flatMap (fun i =>
        cross Ty.arrow (types K i.val p.flip) (types K (n-i.val) p)) ++
      match p with
      | .producer => (List.finRange (n+1)).flatMap fun i =>
          cross Ty.union (types K i.val .producer) (types K (n-i.val) .producer)
      | .demand => (List.finRange (n+1)).flatMap fun i =>
          cross Ty.inter (types K i.val .demand) (types K (n-i.val) .demand)
  termination_by size _ => size
  decreasing_by all_goals first | omega | (have h := i.isLt; omega)

  def rows (K : Nat) : (size : Nat) → (p : Polarity) → List (RecordTy Empty p)
    | 0,_ => []
    | n+1,p =>
      (if n=0 then [.nil] else []) ++
      (List.range K).flatMap fun label =>
        (List.finRange (n+1)).flatMap fun i =>
          cross (RecordTy.cons label) (types K i.val p) (rows K (n-i.val) p)
  termination_by size _ => size
  decreasing_by all_goals first | omega | (have h := i.isLt; omega)
end

private theorem member_atom (K : Nat) {p : Polarity} {t : Ty Empty p}
    (h : t ∈ atoms K p) : t ∈ types K 1 p := by
  rw [types.eq_def]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simpa using h

private theorem member_pair {α β γ : Type} {l : Nat → List α} {r : Nat → List β}
    (f : α → β → γ) (i j : Nat) {x : α} {y : β} (sx : x ∈ l i) (sy : y ∈ r j) :
    f x y ∈ (List.finRange (i+j+1)).flatMap (fun k => cross f (l k.val) (r (i+j-k.val))) := by
  refine List.mem_flatMap.mpr ⟨⟨i,by omega⟩,by simp,?_⟩
  have same : i+j-i=j := by omega
  change f x y ∈ cross f (l i) (r (i+j-i))
  rw [same]
  exact cross_mem f sx sy

private def Fits (K : Nat) (used : List Nat) : Prop := ∀ k ∈ used, k<K

private theorem Fits.left {K : Nat} {xs ys : List Nat} (h : Fits K (xs++ys)) : Fits K xs :=
  fun k used => h k (List.mem_append_left _ used)

private theorem Fits.right {K : Nat} {xs ys : List Nat} (h : Fits K (xs++ys)) : Fits K ys :=
  fun k used => h k (List.mem_append_right _ used)

/-- Every ground type over the fixed finite alphabet is generated at its
exact node count, in either polarity. No assignment shape is assumed. -/
theorem syntax_complete (K : Nat) {p : Polarity} (t : Ty Empty p) :
    Fits K (names t) → t ∈ types K (nodeCount t) p := by
  apply Ty.rec
    (motive_1 := fun p t => Fits K (names t) → t ∈ types K (nodeCount t) p)
    (motive_2 := fun p fs => Fits K (rowNames fs) → fs ∈ rows K (fieldCount fs) p) (t := t)
  case param => intro _ x; exact nomatch x
  case int | bool | unit | never | any =>
    intro p _
    apply member_atom
    simp [atoms]
  case nominal =>
    intro q f bound
    have inside := bound f List.mem_cons_self
    apply member_atom
    exact List.mem_append_right _ (List.mem_map.mpr ⟨f,List.mem_range.mpr inside,rfl⟩)
  case arrow =>
    intro q a b left right fits
    have lh := left fits.left
    have rh := right fits.right
    change Ty.arrow a b ∈ types K (1+nodeCount a+nodeCount b) q
    rw [show 1+nodeCount a+nodeCount b = (nodeCount a+nodeCount b)+1 by omega,types.eq_def]
    apply List.mem_append_left
    exact List.mem_append_right _ (member_pair (l := fun i => types K i q.flip) (r := fun i => types K i q)
      Ty.arrow (nodeCount a) (nodeCount b) lh rh)
  case union =>
    intro a b left right fits
    have lh := left fits.left
    have rh := right fits.right
    change Ty.union a b ∈ types K (1+nodeCount a+nodeCount b) .producer
    rw [show 1+nodeCount a+nodeCount b = (nodeCount a+nodeCount b)+1 by omega,types.eq_def]
    exact List.mem_append_right _ (member_pair (l := fun i => types K i .producer) (r := fun i => types K i .producer)
      Ty.union (nodeCount a) (nodeCount b) lh rh)
  case inter =>
    intro a b left right fits
    have lh := left fits.left
    have rh := right fits.right
    change Ty.inter a b ∈ types K (1+nodeCount a+nodeCount b) .demand
    rw [show 1+nodeCount a+nodeCount b = (nodeCount a+nodeCount b)+1 by omega,types.eq_def]
    exact List.mem_append_right _ (member_pair (l := fun i => types K i .demand) (r := fun i => types K i .demand)
      Ty.inter (nodeCount a) (nodeCount b) lh rh)
  case record =>
    intro q fs ih fits
    have picked := ih fits
    change Ty.record fs ∈ types K (1+fieldCount fs) q
    rw [Nat.add_comm 1,types.eq_def]
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_append_right _ (List.mem_map.mpr ⟨fs,picked,rfl⟩)
  case nil =>
    intro q _
    change RecordTy.nil ∈ rows K 1 q
    rw [rows]
    exact List.mem_append_left _ (by simp)
  case cons =>
    intro q label t rest val tail fits
    have labelFit := fits label List.mem_cons_self
    have pairs : Fits K (names t++rowNames rest) :=
      fun k h => fits k (List.mem_cons_of_mem _ h)
    have lh := val pairs.left
    have rh := tail pairs.right
    change RecordTy.cons label t rest ∈ rows K (1+nodeCount t+fieldCount rest) q
    rw [show 1+nodeCount t+fieldCount rest = (nodeCount t+fieldCount rest)+1 by omega,rows]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨label,List.mem_range.mpr labelFit,member_pair (l := fun i => types K i q) (r := fun i => rows K i q)
        (RecordTy.cons label) (nodeCount t) (fieldCount rest) lh rh⟩)

def boundedTypes (K cap : Nat) (p : Polarity) : List (Ty Empty p) :=
  ((List.range (cap+1)).flatMap (fun size => types K size p)).filter
    fun t => decide (nodeCount t ≤ cap) && (names t).all (fun k => decide (k<K))

theorem bounded_types_exact (K cap : Nat) {p : Polarity} (t : Ty Empty p) :
    t ∈ boundedTypes K cap p ↔ nodeCount t ≤ cap ∧ ∀ k ∈ names t, k<K := by
  unfold boundedTypes
  rw [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · intro h
    exact ⟨h.2.1,fun k hk => of_decide_eq_true (h.2.2 k hk)⟩
  · rintro ⟨small,valid⟩
    exact ⟨List.mem_flatMap.mpr ⟨nodeCount t,List.mem_range.mpr (by omega),syntax_complete K t valid⟩,
      small,fun k hk => decide_eq_true (valid k hk)⟩

#print axioms syntax_complete
#print axioms bounded_types_exact
end Yulang.Goal.FiniteTypeSyntax

namespace Yulang.Goal.ConstraintLanguage

/-- An emitted comparison is not always pointwise inclusion of probes.
Keep the all-cast producer order, empty acceptance, cross-polarity
coherence and arrow-domain order as distinct obligations. -/
inductive Fact (n : Nat) where
  | below (source target : Ty (Fin n) .producer)
  | emptyBelow (source target : Ty (Fin n) .producer)
  | accepts (source : Ty (Fin n) .producer) (target : Ty (Fin n) .demand)
  | observes (available : Ty (Fin n) .demand) (required : Ty (Fin n) .producer)
  | domain (source target : Ty (Fin n) .demand)
  deriving DecidableEq

abbrev Assignment (n : Nat) := (p : Polarity) → Fin n → Ty Empty p

def Fact.holds {n : Nat} (a : Assignment n) : Fact n → Prop
  | .below s t => Subtype (s.subst a) (t.subst a)
  | .emptyBelow s t => ∀ d, Accepts CastTable.empty (t.subst a) d → Accepts CastTable.empty (s.subst a) d
  | .accepts s t => Accepts CastTable.empty (s.subst a) (t.subst a)
  | .observes d p =>
    ∀ casts depth test, Probe.holdsAt casts depth (p.subst a) test →
      Probe.holdsAt casts depth (d.subst a) test
  | .domain s t => ArrowOrderExact.DomainOrder (s.subst a) (t.subst a)

/-- Translate every possible asynchronous or compositional emission, including
un-normalized, open structural endpoints. No classifier can fail here. -/
def ofBound {n : Nat} : Bound (Fin n) → Fact n
  | .subtype s t => .below s t
  | .accepts s t => .accepts s t

@[simp] theorem ofBound_exact {n : Nat} (a : Assignment n) (row : Bound (Fin n)) :
    (ofBound row).holds a ↔ Apply.Holds a row := by
  cases row <;> rfl

def coherence {n : Nat} (i : Fin n) : Fact n := .observes (.param i) (.param i)

def facts (s : Scheme) : List (Fact s.parameters) :=
  s.bounds.map ofBound ++ (List.finRange s.parameters).map coherence

def Model {n : Nat} (rows : List (Fact n)) (a : Assignment n) : Prop :=
  ∀ f ∈ rows, f.holds a

theorem model_exact (s : Scheme) (a : Assignment s.parameters) :
    Model (facts s) a ↔ Intro.Compatible a ∧ ∀ f ∈ s.bounds, Apply.Holds a f := by
  constructor
  · intro model
    refine ⟨fun i => ?_,fun row mem => ?_⟩
    · exact model (coherence i) (List.mem_append_right _
        (List.mem_map.mpr ⟨i,by simp,rfl⟩))
    · exact (ofBound_exact a row).mp
        (model (ofBound row) (List.mem_append_left _ (List.mem_map.mpr ⟨row,mem,rfl⟩)))
  · rintro ⟨compatible,written⟩ fact mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨row,inside,rfl⟩ := List.mem_map.mp h
      exact (ofBound_exact a row).mpr (written row inside)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact compatible i

/-- The new constraint language preserves exactly the old assignments and
all public instantiations, not just the existence of one accepted type. -/
theorem instance_exact (s : Scheme) (t : MonoTy) :
    s.Instance t ↔ ∃ a : Assignment s.parameters, Model (facts s) a ∧ s.body.subst a = t := by
  constructor
  · rintro ⟨a,compatible,written,rfl⟩
    exact ⟨a,(model_exact s a).mpr ⟨compatible,fun r mem => by cases r <;> exact written _ mem⟩,rfl⟩
  · rintro ⟨a,model,rfl⟩
    obtain ⟨compatible,written⟩ := (model_exact s a).mp model
    exact ⟨a,compatible,fun r mem => by cases r <;> exact written _ mem,rfl⟩

theorem emission_covered (s : Scheme) {r : Bound (Fin s.parameters)} (emitted : r ∈ s.bounds) :
    ofBound r ∈ facts s :=
  List.mem_append_left _ (List.mem_map.mpr ⟨r,emitted,rfl⟩)

/-- The codomain is covariant, but source and target formals are related
by frozen all-cast domain order, not by equal signed variables. -/
theorem below_arrow {n : Nat} (a : Assignment n)
    (i j : Ty (Fin n) .demand) (u v : Ty (Fin n) .producer) :
    (Fact.below (.arrow i u) (.arrow j v)).holds a ↔
      (Fact.domain i j).holds a ∧ (Fact.below u v).holds a :=
  ArrowOrderExact.subtype_iff _ _ _ _

theorem accepts_arrow {n : Nat} (a : Assignment n)
    (i : Ty (Fin n) .demand) (j u : Ty (Fin n) .producer) (v : Ty (Fin n) .demand) :
    (Fact.accepts (.arrow i u) (.arrow j v)).holds a ↔
      (Fact.accepts j i).holds a ∧ (Fact.accepts u v).holds a := by
  change Accepts CastTable.empty (.arrow (i.subst a) (u.subst a))
      (.arrow (j.subst a) (v.subst a)) ↔ _
  refine ⟨fun full => ⟨?_,FunctionOrder.arrow_output _ _ _ _ _ full⟩,
    fun ⟨domain,output⟩ => FunctionOrder.arrow_accepts_intro _ _ _ _ _ domain output⟩
  intro k test observation
  have arrow := full (k+1) (.call (j.subst a) .trivial)
    ⟨fun _ x => x,CastExtension.triv CastTable.empty (k+1) (v.subst a)⟩
  exact arrow.1 test observation

end Yulang.Goal.ConstraintLanguage
namespace Yulang.Goal.ConstraintWorklist

variable {α : Type} [DecidableEq α]

/-- Select distinct consequences that are in the remaining universe and
not already known. Selection does not depend on an external budget. -/
def next (derive : List α → List α) (remaining seen : List α) : List α :=
  (derive seen).eraseDups.filter fun f => !seen.contains f && remaining.contains f

theorem next_exact (derive : List α → List α) (remaining seen : List α) (f : α) :
    f ∈ next derive remaining seen ↔ f ∈ derive seen ∧ f ∉ seen ∧ f ∈ remaining := by
  simp [next,List.contains_eq_mem]

def retire (remaining picked : List α) : List α :=
  remaining.filter fun f => !picked.contains f

theorem retire_exact (remaining picked : List α) (f : α) :
    f ∈ retire remaining picked ↔ f ∈ remaining ∧ f ∉ picked := by
  simp [retire,List.contains_eq_mem]

private theorem retire_shorter (derive : List α → List α) (remaining seen : List α)
    (f : α) (fs : List α) (h : next derive remaining seen = f::fs) :
    (retire remaining (f::fs)).length < remaining.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  have mem : f ∈ next derive remaining seen := h ▸ List.mem_cons_self
  refine ⟨f,((next_exact _ _ _ _).mp mem).2.2,?_⟩
  simp

/-- Every nonempty round retires at least one fact from the finite
universe. The executable recursion follows that strict decrease. -/
def close (derive : List α → List α) (remaining seen : List α) : List α :=
  match _h : next derive remaining seen with
  | [] => seen
  | f::fs => close derive (retire remaining (f::fs)) ((f::fs) ++ seen)
termination_by remaining.length
decreasing_by apply retire_shorter derive remaining seen; assumption

theorem closed (derive : List α → List α) (remaining seen : List α) :
    let result := close derive remaining seen
    (seen ⊆ result) ∧ (result ⊆ seen ++ remaining) ∧
      ∀ f, f ∈ derive result → f ∈ seen ++ remaining → f ∈ result := by
  rw [close]
  split
  · rename_i absent
    refine ⟨fun _ h => h,fun _ h => List.mem_append_left _ h,?_⟩
    intro f generated inside
    rcases List.mem_append.mp inside with already | available
    · exact already
    · by_cases mem : f ∈ seen
      · exact mem
      · have impossible := (next_exact derive remaining seen f).mpr ⟨generated,mem,available⟩
        rw [absent] at impossible
        cases impossible
  · rename_i h hs found
    let selection := h::hs
    have picked : ∀ f ∈ selection, f ∈ remaining :=
      fun f mem => ((next_exact derive remaining seen f).mp (found ▸ mem)).2.2
    have ih := closed derive (retire remaining selection) (selection ++ seen)
    refine ⟨fun _ old => ih.1 (List.mem_append_right _ old),?_,?_⟩
    · intro f present
      rcases List.mem_append.mp (ih.2.1 present) with head | tail
      · rcases List.mem_append.mp head with new | old
        · exact List.mem_append_right _ (picked f new)
        · exact List.mem_append_left _ old
      · exact List.mem_append_right _ ((retire_exact _ _ _).mp tail).1
    · intro f consequence possible
      apply ih.2.2 f consequence
      rcases List.mem_append.mp possible with placed | notYet
      · exact List.mem_append_left _ (List.mem_append_right _ placed)
      · by_cases chosen : f ∈ selection
        · exact List.mem_append_left _ (List.mem_append_left _ chosen)
        · exact List.mem_append_right _ ((retire_exact _ _ _).mpr ⟨notYet,chosen⟩)
termination_by remaining.length
decreasing_by apply retire_shorter derive remaining seen; assumption

/-- The closure lies in any invariant containing the original facts and
closed under generation of consequences. -/
theorem preserves (derive : List α → List α) (remaining seen : List α) (P : α → Prop)
    (ready : ∀ f ∈ seen, P f)
    (rule : ∀ xs, (∀ f ∈ xs, P f) → ∀ f ∈ derive xs, P f) :
    ∀ f ∈ close derive remaining seen, P f := by
  rw [close]
  split
  · exact ready
  · rename_i h hs found
    apply preserves derive (retire remaining (h::hs)) ((h::hs)++seen) P _ rule
    intro f member
    rcases List.mem_append.mp member with new | old
    · exact rule seen ready _ ((next_exact derive _ _ _).mp (found ▸ new)).1
    · exact ready _ old
termination_by remaining.length
decreasing_by apply retire_shorter derive remaining seen; assumption

end Yulang.Goal.ConstraintWorklist
namespace Yulang.Goal.ConstraintLanguage

/-- Written type occurrences, keeping the two signs physically distinct. -/
inductive Part (n : Nat) where
  | pos : Ty (Fin n) .producer → Part n
  | neg : Ty (Fin n) .demand → Part n
  deriving DecidableEq

def pack {n : Nat} : (p : Polarity) → Ty (Fin n) p → Part n
  | .producer, t => .pos t
  | .demand, t => .neg t

def directFields {n : Nat} {p : Polarity} : RecordTy (Fin n) p → List (Part n)
  | .nil => []
  | .cons _ t rest => pack p t :: directFields rest

def direct {n : Nat} {p : Polarity} : Ty (Fin n) p → List (Part n)
  | .arrow i o => [pack p.flip i, pack p o]
  | .union l r => [.pos l,.pos r]
  | .inter l r => [.neg l,.neg r]
  | .record fields => directFields fields
  | _ => []

def Part.children {n : Nat} : Part n → List (Part n)
  | .pos t => direct t
  | .neg t => direct t

theorem pack_children {n : Nat} {p : Polarity} (t : Ty (Fin n) p) :
    (pack p t).children = direct t := by cases p <;> rfl

mutual
  def subterms {n : Nat} {p : Polarity} (t : Ty (Fin n) p) : List (Part n) :=
    pack p t :: (match t with
      | .arrow i o => subterms i ++ subterms o
      | .union l r => subterms l ++ subterms r
      | .inter l r => subterms l ++ subterms r
      | .record fields => fieldTerms fields
      | _ => [])
  termination_by structural t

  def fieldTerms {n : Nat} {p : Polarity} (fields : RecordTy (Fin n) p) : List (Part n) :=
    match fields with
    | .nil => []
    | .cons _ t rest => subterms t ++ fieldTerms rest
  termination_by structural fields
end

theorem root_mem {n : Nat} {p : Polarity} (t : Ty (Fin n) p) :
    pack p t ∈ subterms t := by
  rw [subterms.eq_def]
  exact List.mem_cons_self

def Stable {n : Nat} (xs : List (Part n)) : Prop :=
  ∀ a ∈ xs, a.children ⊆ xs

private theorem stable_empty {n : Nat} : Stable ([] : List (Part n)) := by
  intro _ h
  cases h

private theorem stable_cons {n : Nat} (a : Part n) (xs : List (Part n))
    (children : a.children ⊆ xs) (stable : Stable xs) : Stable (a :: xs) := by
  intro x mem q child
  rcases List.mem_cons.mp mem with rfl | old
  · exact List.mem_cons.mpr (.inr (children child))
  · exact List.mem_cons.mpr (.inr (stable _ old child))

private theorem stable_append {n : Nat} {xs ys : List (Part n)}
    (left : Stable xs) (right : Stable ys) : Stable (xs ++ ys) := by
  intro x mem y one
  rcases List.mem_append.mp mem with l | r
  · exact List.mem_append_left _ (left _ l one)
  · exact List.mem_append_right _ (right _ r one)

private theorem stable_flatMap {α : Type} {n : Nat} (xs : List α) (f : α → List (Part n))
    (ok : ∀ a ∈ xs, Stable (f a)) : Stable (xs.flatMap f) := by
  intro x mem y child
  obtain ⟨root,used,below⟩ := List.mem_flatMap.mp mem
  exact List.mem_flatMap.mpr ⟨root,used,ok root used x below child⟩

private theorem fields_roots {n : Nat} {p : Polarity} (fields : RecordTy (Fin n) p) :
    directFields fields ⊆ fieldTerms fields := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ fs => directFields fs ⊆ fieldTerms fs) (t := fields)
  all_goals try (intros; exact True.intro)
  case nil => intro p; simp [directFields,fieldTerms]
  case cons =>
    intro p label t rest _ ih x used
    rcases List.mem_cons.mp used with rfl | other
    · exact List.mem_append_left _ (root_mem t)
    · exact List.mem_append_right _ (ih other)

private theorem direct_pair {n : Nat} {p q : Polarity}
    (a : Ty (Fin n) p) (b : Ty (Fin n) q) :
    [pack p a,pack q b] ⊆ subterms a ++ subterms b := by
  intro x h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact List.mem_append_left _ (root_mem a)
  · exact List.mem_append_right _ (root_mem b)

/-- The alphabet is closed under immediate children, including all fields
of a record and the opposite-sign domain of each arrow. -/
theorem subterms_stable {n : Nat} {p : Polarity} (t : Ty (Fin n) p) :
    Stable (subterms t) := by
  apply Ty.rec
    (motive_1 := fun _ t => Stable (subterms t))
    (motive_2 := fun _ fs => Stable (fieldTerms fs)) (t := t)
  case param | int | bool | unit | never | any | nominal =>
    intros
    rw [subterms.eq_def]
    exact stable_cons _ _ (by rw [pack_children]; simp [direct]) stable_empty
  case arrow =>
    intro p d o id io
    rw [subterms.eq_def]
    exact stable_cons _ _ (by rw [pack_children]; exact direct_pair d o) (stable_append id io)
  case union =>
    intro l r il ir
    rw [subterms.eq_def]
    exact stable_cons _ _ (by rw [pack_children]; exact direct_pair l r) (stable_append il ir)
  case inter =>
    intro l r il ir
    rw [subterms.eq_def]
    exact stable_cons _ _ (by rw [pack_children]; exact direct_pair l r) (stable_append il ir)
  case record =>
    intro p f ih
    rw [subterms.eq_def]
    exact stable_cons _ _ (by rw [pack_children]; exact fields_roots f) ih
  case nil => intro p; exact stable_empty
  case cons => intro p l t f it ir; exact stable_append it ir

def Part.subterms {n : Nat} : Part n → List (Part n)
  | .pos t => ConstraintLanguage.subterms t
  | .neg t => ConstraintLanguage.subterms t

theorem part_root {n : Nat} (a : Part n) : a ∈ a.subterms := by
  cases a <;> exact root_mem _

theorem part_stable {n : Nat} (a : Part n) : Stable a.subterms := by
  cases a <;> exact subterms_stable _

def Fact.left {n : Nat} : Fact n → Part n
  | .below x _ | .emptyBelow x _ | .accepts x _ => .pos x
  | .domain x _ | .observes x _ => .neg x

def Fact.right {n : Nat} : Fact n → Part n
  | .below _ y | .emptyBelow _ y | .observes _ y => .pos y
  | .domain _ y | .accepts _ y => .neg y

def comparisons {n : Nat} : Part n → Part n → List (Fact n)
  | .pos x, .pos y => [.below x y,.emptyBelow x y]
  | .pos x, .neg y => [.accepts x y]
  | .neg x, .pos y => [.observes x y]
  | .neg x, .neg y => [.domain x y]

theorem comparisons_exact {n : Nat} (x y : Part n) (f : Fact n) :
    f ∈ comparisons x y ↔ f.left = x ∧ f.right = y := by
  cases x <;> cases y <;> cases f <;>
    simp [comparisons,Fact.left,Fact.right,and_comm]

def alphabet (s : Scheme) : List (Part s.parameters) :=
  subterms s.body ++ (facts s).flatMap fun f => f.left.subterms ++ f.right.subterms

def catalog {n : Nat} (xs : List (Part n)) : List (Fact n) :=
  let named := xs.eraseDups
  named.flatMap fun x => named.flatMap (comparisons x)

theorem alphabet_stable (s : Scheme) : Stable (alphabet s) :=
  stable_append (subterms_stable s.body)
    (stable_flatMap (facts s) _ fun f _ => stable_append (part_stable f.left) (part_stable f.right))

theorem catalog_exact {n : Nat} (xs : List (Part n)) (f : Fact n) :
    f ∈ catalog xs ↔ f.left ∈ xs ∧ f.right ∈ xs := by
  unfold catalog
  constructor
  · intro h
    obtain ⟨x,l,rest⟩ := List.mem_flatMap.mp h
    obtain ⟨y,r,found⟩ := List.mem_flatMap.mp rest
    obtain ⟨rfl,rfl⟩ := (comparisons_exact _ _ _).mp found
    exact ⟨List.mem_eraseDups.mp l,List.mem_eraseDups.mp r⟩
  · rintro ⟨l,r⟩
    exact List.mem_flatMap.mpr ⟨f.left,List.mem_eraseDups.mpr l,List.mem_flatMap.mpr
      ⟨f.right,List.mem_eraseDups.mpr r,(comparisons_exact _ _ _).mpr ⟨rfl,rfl⟩⟩⟩

theorem every_fact_written (s : Scheme) {f : Fact s.parameters} (h : f ∈ facts s) :
    f ∈ catalog (alphabet s) := by
  apply (catalog_exact _ _).mpr
  exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,h,List.mem_append_left _ (part_root f.left)⟩),
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,h,List.mem_append_right _ (part_root f.right)⟩)⟩

end Yulang.Goal.ConstraintLanguage
namespace Yulang.Goal.ConstraintLanguage

/-- Uniform structural decomposition of a comparison, regardless of which
source construct produced it. An opaque obligation remains in the state. -/
def split {n : Nat} : Fact n → Option (List (Fact n))
  | .below (.union l r) t => some [.below l t, .below r t]
  | .emptyBelow (.union l r) t => some [.emptyBelow l t, .emptyBelow r t]
  | .below (.arrow i o) (.arrow j v) => some [.domain i j,.below o v]
  | .accepts (.union l r) d => some [.accepts l d,.accepts r d]
  | .accepts p (.inter l r) => some [.accepts p l,.accepts p r]
  | .accepts (.arrow i o) (.arrow j v) => some [.accepts j i,.accepts o v]
  | _ => none

private theorem model_pair {n : Nat} (a : Assignment n) (x y : Fact n) :
    Model [x,y] a ↔ x.holds a ∧ y.holds a := by
  simp [Model,or_imp,forall_and]

theorem split_exact {n : Nat} (a : Assignment n) {f : Fact n} {out : List (Fact n)}
    (got : split f = some out) : f.holds a ↔ Model out a := by
  unfold split at got
  split at got <;> cases got
  · rw [model_pair]
    exact Order.union_is_join _ _ _
  · rw [model_pair]
    exact ⟨fun h => ⟨fun d need => ((Order.accepts_union_iff _ _ _ _).mp (h d need)).1,
      fun d need => ((Order.accepts_union_iff _ _ _ _).mp (h d need)).2⟩,
      fun ⟨l,r⟩ d need => (Order.accepts_union_iff _ _ _ _).mpr ⟨l d need,r d need⟩⟩
  · rw [model_pair]
    exact below_arrow a _ _ _ _
  · rw [model_pair]
    exact Order.accepts_union_iff _ _ _ _
  · rw [model_pair]
    exact Order.accepts_inter_iff _ _ _ _
  · rw [model_pair]
    exact accepts_arrow a _ _ _ _

def Supported {n : Nat} (xs : List (Part n)) (f : Fact n) : Prop :=
  f.left ∈ xs ∧ f.right ∈ xs

theorem split_support {n : Nat} (xs : List (Part n)) (stable : Stable xs)
    {f k : Fact n} {out : List (Fact n)} (input : Supported xs f)
    (got : split f = some out) (member : k ∈ out) : Supported xs k := by
  have l : f.left.children ⊆ xs := stable _ input.1
  have r : f.right.children ⊆ xs := stable _ input.2
  unfold split at got
  split at got <;> cases got
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
  all_goals
    constructor
    all_goals
      first
      | exact input.1
      | exact input.2
      | (apply l; simp [Fact.left,Fact.right,Part.children,direct,pack,Polarity.flip]; done)
      | (apply r; simp [Fact.left,Fact.right,Part.children,direct,pack,Polarity.flip]; done)

open SharedRecordCertificate (readField fieldLabels read_walks_with_subst read_label)

private def fieldPairs {n : Nat} {q : Polarity}
    (source : RecordTy (Fin n) .producer) (target : RecordTy (Fin n) q) :
    List (Ty (Fin n) .producer × Ty (Fin n) q) :=
  (fieldLabels target).filterMap fun l => do
    let s ← readField source l
    let t ← readField target l
    some (s,t)

private theorem fieldPairs_mem {n : Nat} {q : Polarity}
    (source : RecordTy (Fin n) .producer) (target : RecordTy (Fin n) q)
    (s : Ty (Fin n) .producer) (t : Ty (Fin n) q) :
    (s,t) ∈ fieldPairs source target ↔
      ∃ l, readField source l = some s ∧ readField target l = some t := by
  unfold fieldPairs
  constructor
  · intro h
    obtain ⟨l,_,hit⟩ := List.mem_filterMap.mp h
    cases left : readField source l <;> cases right : readField target l <;>
      simp [left,right] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨l,left,right⟩
  · rintro ⟨l,left,right⟩
    exact List.mem_filterMap.mpr ⟨l,read_label _ _ _ right,by simp [left,right]⟩

/-- Some visible required label is absent on the source. This syntactic
contradiction is not encoded by inventing a type outside the alphabet. -/
def missingVisible {n : Nat} {q : Polarity}
    (source : RecordTy (Fin n) .producer) (target : RecordTy (Fin n) q) : Bool :=
  (fieldLabels target).any fun l => (readField target l).isSome && (readField source l).isNone

theorem missingVisible_iff {n : Nat} {q : Polarity}
    (source : RecordTy (Fin n) .producer) (target : RecordTy (Fin n) q) :
    missingVisible source target = true ↔
      ∃ l t, readField target l = some t ∧ readField source l = none := by
  unfold missingVisible
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l,_,checked⟩
    obtain ⟨visible,absent⟩ := Bool.and_eq_true_iff.mp checked
    cases found : readField target l with
    | none => simp [found] at visible
    | some t =>
      exact ⟨l,t,found,by cases find : readField source l <;> simp_all⟩
  · rintro ⟨l,t,found,absent⟩
    exact ⟨l,read_label _ _ _ found,by simp [found,absent]⟩

private theorem field_supported {n : Nat} {q : Polarity} (r : RecordTy (Fin n) q) (l : Nat)
    (x : Ty (Fin n) q) (h : readField r l = some x) : pack q x ∈ directFields r := by
  revert x h
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun p fs => ∀ x, readField fs l = some x → pack p x ∈ directFields fs) (t := r)
  all_goals try (intros; exact True.intro)
  case nil => intro p x bad; simp [readField] at bad
  case cons =>
    intro p key t tail _ ih x found
    by_cases eq : key = l
    · have same : t = x := by simpa [readField,eq] using found
      subst x
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ (by simpa [readField,eq] using found))

private theorem field_semantics {n : Nat} {q : Polarity} (a : Assignment n)
    (source : RecordTy (Fin n) .producer) (target : RecordTy (Fin n) q)
    (relation : MonoTy → Ty Empty q → Prop) :
    (∀ l t, CastExtension.fieldAt (target.subst a) l = some t →
      ∃ s, CastExtension.fieldAt (source.subst a) l = some s ∧ relation s t) ↔
    missingVisible source target = false ∧
      ∀ z ∈ fieldPairs source target, relation (z.1.subst a) (z.2.subst a) := by
  constructor
  · intro all
    refine ⟨?_,?_⟩
    · cases miss : missingVisible source target with
      | false => rfl
      | true =>
        obtain ⟨l,t,need,absent⟩ := (missingVisible_iff source target).mp miss
        obtain ⟨s,present,_⟩ := all l (t.subst a)
          (by rw [read_walks_with_subst,need]; rfl)
        rw [read_walks_with_subst,absent] at present
        contradiction
    · rintro ⟨s,t⟩ seen
      obtain ⟨l,avail,need⟩ := (fieldPairs_mem source target s t).mp seen
      obtain ⟨z,got,rel⟩ := all l (t.subst a)
        (by rw [read_walks_with_subst,need]; rfl)
      rw [read_walks_with_subst,avail] at got
      cases got
      exact rel
  · rintro ⟨noMissing,relations⟩ l t need
    rw [read_walks_with_subst] at need
    cases targetField : readField target l with
    | none => simp [targetField] at need
    | some tt =>
      simp only [targetField,Option.map_some,Option.some.injEq] at need
      subst t
      cases sourceField : readField source l with
      | none =>
        have bad := (missingVisible_iff source target).mpr ⟨l,tt,targetField,sourceField⟩
        rw [noMissing] at bad
        contradiction
      | some ss =>
        exact ⟨ss.subst a,by rw [read_walks_with_subst,sourceField]; rfl,
          relations (ss,tt) ((fieldPairs_mem source target ss tt).mpr ⟨l,sourceField,targetField⟩)⟩

def projection {n : Nat} : Fact n → List (Fact n)
  | .below (.record x) (.record y) => (fieldPairs x y).map (fun (s,t) => .below s t)
  | .accepts (.record x) (.record y) => (fieldPairs x y).map (fun (s,t) => .accepts s t)
  | _ => []

theorem record_below_exact {n : Nat} (a : Assignment n)
    (source target : RecordTy (Fin n) .producer) :
    (Fact.below (.record source) (.record target)).holds a ↔
      missingVisible source target = false ∧ Model (projection (.below (.record source) (.record target))) a := by
  change Subtype (.record (source.subst a)) (.record (target.subst a)) ↔ _
  rw [ExactRecord.subtype_iff]
  change (∀ l t, CastExtension.fieldAt (target.subst a) l = some t →
    ∃ s, CastExtension.fieldAt (source.subst a) l = some s ∧ Subtype s t) ↔ _
  rw [field_semantics a source target Subtype]
  simp only [projection, Model, List.forall_mem_map]
  rfl

theorem record_accepts_exact {n : Nat} (a : Assignment n)
    (source : RecordTy (Fin n) .producer) (target : RecordTy (Fin n) .demand) :
    (Fact.accepts (.record source) (.record target)).holds a ↔
      missingVisible source target = false ∧ Model (projection (.accepts (.record source) (.record target))) a := by
  change Accepts CastTable.empty (.record (source.subst a)) (.record (target.subst a)) ↔ _
  rw [RecordOrder.record_acceptance,field_semantics a source target (Accepts CastTable.empty)]
  simp only [projection, Model, List.forall_mem_map]
  rfl

theorem projection_sound {n : Nat} (a : Assignment n) {f : Fact n} (valid : f.holds a) :
    Model (projection f) a := by
  unfold projection
  split
  · exact (record_below_exact a _ _).mp valid |>.2
  · exact (record_accepts_exact a _ _).mp valid |>.2
  · intro _ absent; cases absent

theorem projection_support {n : Nat} (xs : List (Part n)) (stable : Stable xs)
    {f k : Fact n} (input : Supported xs f) (mem : k ∈ projection f) : Supported xs k := by
  have left := stable _ input.1
  have right := stable _ input.2
  unfold projection at mem
  split at mem
  all_goals try (cases mem)
  all_goals
    obtain ⟨⟨s,t⟩,seen,rfl⟩ := List.mem_map.mp mem
    obtain ⟨l,one,two⟩ := (fieldPairs_mem _ _ s t).mp seen
    exact ⟨left (field_supported _ l _ one),right (field_supported _ l _ two)⟩

/-- All-cast subtyping implies the empty-table version, but the converse
is not used. In particular the coherence bridge yields only empty order. -/
def restrictToEmpty {n : Nat} : Fact n → List (Fact n)
  | .below x y => [.emptyBelow x y]
  | _ => []

theorem restrict_sound {n : Nat} (a : Assignment n) {f : Fact n} (valid : f.holds a) :
    Model (restrictToEmpty f) a := by
  intro k mem
  unfold restrictToEmpty at mem
  split at mem
  · simp only [List.mem_singleton] at mem
    subst k
    exact valid CastTable.empty
  · cases mem

theorem restrict_support {n : Nat} {xs : List (Part n)} {f k : Fact n}
    (input : Supported xs f) (mem : k ∈ restrictToEmpty f) : Supported xs k := by
  unfold restrictToEmpty at mem
  split at mem
  · simp only [List.mem_singleton] at mem
    subst k
    exact input
  · cases mem

def structural {n : Nat} (f : Fact n) : List (Fact n) :=
  (split f).getD [] ++ projection f ++ restrictToEmpty f

theorem structural_sound {n : Nat} (a : Assignment n) {f : Fact n} (h : f.holds a) :
    Model (structural f) a := by
  intro k mem
  rcases List.mem_append.mp mem with harder | restricted
  · rcases List.mem_append.mp harder with expanded | projected
    · cases result : split f with
      | none => simp [result] at expanded
      | some rows => exact (split_exact a result).mp h _ (by simpa [result] using expanded)
    · exact projection_sound a h k projected
  · exact restrict_sound a h k restricted

theorem structural_support {n : Nat} (xs : List (Part n)) (stable : Stable xs)
    {f k : Fact n} (input : Supported xs f) (mem : k ∈ structural f) : Supported xs k := by
  rcases List.mem_append.mp mem with harder | restricted
  · rcases List.mem_append.mp harder with expanded | projected
    · cases result : split f with
      | none => simp [result] at expanded
      | some rows => exact split_support xs stable input result (by simpa [result] using expanded)
    · exact projection_support xs stable input projected
  · exact restrict_support input restricted

theorem domain_into_accepted (arg : MonoTy) {i j : Demand}
    (edge : ArrowOrderExact.DomainOrder i j) (fits : Accepts CastTable.empty arg j) :
    Accepts CastTable.empty arg i := by
  have check := edge CastTable.empty arg
    (FunctionOrder.arrow_accepts_intro _ _ _ _ _ fits (FunctionOrder.acceptsAny _ _))
  intro k q need
  exact (check (k+1) (.call arg .trivial) ⟨fun _ h => h,True.intro⟩).1 q need

/-- Compose matching ends. Domain implication runs backwards when used to
check a supplied argument, but composes forwards with another domain order. -/
def compose {n : Nat} : Fact n → Fact n → List (Fact n)
  | .below p q,.below r t => if q = r then [.below p t] else []
  | .emptyBelow p q,.emptyBelow r t => if q = r then [.emptyBelow p t] else []
  | .emptyBelow p q,.accepts r t => if q = r then [.accepts p t] else []
  | .accepts p d,.observes e q => if d = e then [.emptyBelow p q] else []
  | .domain p q,.domain r t => if q = r then [.domain p t] else []
  | .domain i j,.accepts p d => if j = d then [.accepts p i] else []
  | _,_ => []

theorem compose_sound {n : Nat} (a : Assignment n) {f g k : Fact n}
    (left : f.holds a) (right : g.holds a) (mem : k ∈ compose f g) : k.holds a := by
  unfold compose at mem
  split at mem
  all_goals try (cases mem)
  all_goals
    split at mem
    next same =>
      simp only [List.mem_singleton] at mem
      subst k
      subst_vars
      first
      | exact Order.subtype_trans left right
      | exact fun d strong => left d (right d strong)
      | exact left _ right
      | exact fun d wanted k probe obs => left k probe (right CastTable.empty k probe (wanted k probe obs))
      | exact fun c arg accepts => left c arg (right c arg accepts)
      | exact domain_into_accepted _ left right
    next no => cases mem

theorem compose_support {n : Nat} {xs : List (Part n)} {f g k : Fact n}
    (l : Supported xs f) (r : Supported xs g) (mem : k ∈ compose f g) : Supported xs k := by
  unfold compose at mem
  split at mem
  all_goals try (cases mem)
  all_goals
    split at mem
    next _ =>
      simp only [List.mem_singleton] at mem
      subst k
      first | exact ⟨l.1,r.2⟩ | exact ⟨r.1,l.1⟩
    next _ => cases mem

def propagation {n : Nat} (rows : List (Fact n)) : List (Fact n) :=
  rows.flatMap fun x => structural x ++ rows.flatMap (compose x)

private theorem propagation_cases {n : Nat} {rows : List (Fact n)} {k : Fact n}
    (mem : k ∈ propagation rows) :
    (∃ f ∈ rows, k ∈ structural f) ∨ (∃ f ∈ rows, ∃ g ∈ rows, k ∈ compose f g) := by
  obtain ⟨f,member,implied⟩ := List.mem_flatMap.mp mem
  rcases List.mem_append.mp implied with one | many
  · exact Or.inl ⟨f,member,one⟩
  · obtain ⟨g,inRows,implied⟩ := List.mem_flatMap.mp many
    exact Or.inr ⟨f,member,g,inRows,implied⟩

theorem propagation_sound {n : Nat} (a : Assignment n) (rows : List (Fact n))
    (valid : Model rows a) : Model (propagation rows) a := by
  intro k mem
  rcases propagation_cases mem with ⟨f,here,fromSplit⟩ | rest
  · exact structural_sound a (valid _ here) _ fromSplit
  · obtain ⟨f,here,g,there,derived⟩ := rest
    exact compose_sound a (valid _ here) (valid _ there) derived

theorem propagation_support {n : Nat} (xs : List (Part n)) (stable : Stable xs)
    (rows : List (Fact n)) (set : ∀ f ∈ rows, Supported xs f) :
    ∀ k ∈ propagation rows, Supported xs k := by
  intro k mem
  rcases propagation_cases mem with ⟨f,here,fromSplit⟩ | rest
  · exact structural_support xs stable (set _ here) fromSplit
  · obtain ⟨f,here,g,there,derived⟩ := rest
    exact compose_support (set _ here) (set _ there) derived

/-- Saturation implements the current general necessary rules. Its
result is not yet a satisfiability decision. -/
def saturate (s : Scheme) : List (Fact s.parameters) :=
  ConstraintWorklist.close propagation (catalog (alphabet s)) (facts s)

theorem saturate_model_exact (s : Scheme) (a : Assignment s.parameters) :
    Model (saturate s) a ↔ Model (facts s) a := by
  constructor
  · intro closed f mem
    exact closed _ ((ConstraintWorklist.closed propagation _ _).1 mem)
  · intro original
    exact ConstraintWorklist.preserves propagation (catalog (alphabet s)) (facts s)
      (fun f => f.holds a) original (propagation_sound a)

theorem saturate_is_closed (s : Scheme) :
    ∀ f ∈ propagation (saturate s), f ∈ saturate s := by
  intro f derived
  have h := ConstraintWorklist.closed propagation (catalog (alphabet s)) (facts s)
  have inputSupported : ∀ g ∈ saturate s, Supported (alphabet s) g := by
    intro g mem
    apply (catalog_exact _ _).mp
    rcases List.mem_append.mp (h.2.1 mem) with initial | later
    · exact every_fact_written s initial
    · exact later
  have cats := (catalog_exact _ _).mpr
    (propagation_support _ (alphabet_stable s) _ inputSupported f derived)
  exact h.2.2 f derived (List.mem_append_right _ cats)

theorem saturate_instance_exact (s : Scheme) (t : MonoTy) :
    s.Instance t ↔ ∃ a : Assignment s.parameters, Model (saturate s) a ∧ s.body.subst a = t := by
  rw [instance_exact]
  simp only [saturate_model_exact]

end Yulang.Goal.ConstraintLanguage
namespace Yulang.Goal.ConstraintLanguage

open DemandContainment (Includes)

private theorem includes_cons {p : Polarity} (label : Nat)
    {x y : Ty Empty p} {xs ys : RecordTy Empty p}
    (first : Includes x y) (rest : Includes (.record xs) (.record ys)) :
    Includes (.record (.cons label x xs)) (.record (.cons label y ys)) := by
  intro c k probe given
  cases probe
  case field wanted test =>
    obtain ⟨t,loc,seen⟩ := (CastExtension.holds_field _ _ _ _ _).mp given
    by_cases same : label = wanted
    · subst wanted
      simp [CastExtension.fieldAt] at loc
      subst t
      apply (CastExtension.holds_field _ _ _ _ _).mpr
      exact ⟨y,by simp [CastExtension.fieldAt], first c k test seen⟩
    · have inOld : CastExtension.fieldAt xs wanted = some t := by
        simpa [CastExtension.fieldAt,same] using loc
      have prior := (CastExtension.holds_field _ _ _ _ _).mpr ⟨t,inOld,seen⟩
      obtain ⟨u,atNew,got⟩ := (CastExtension.holds_field _ _ _ _ _).mp (rest c k _ prior)
      exact (CastExtension.holds_field _ _ _ _ _).mpr
        ⟨u,by simpa [CastExtension.fieldAt,same] using atNew,got⟩
  all_goals cases k <;> exact given

private def OrderedView {n : Nat} (a b : Assignment n) {p : Polarity} (t : Ty (Fin n) p) : Prop :=
  match p with
  | .producer => Includes (t.subst a) (t.subst b)
  | .demand => Includes (t.subst b) (t.subst a)

/-- Substituting more informative producer views and less demanding
requirement views changes every written type monotonically in its sign.
The domain case reverses both inclusion and polarity. -/
theorem signed_substitution {n : Nat} (a b : Assignment n)
    (pos : ∀ i, Includes (a .producer i) (b .producer i))
    (neg : ∀ i, Includes (b .demand i) (a .demand i))
    {p : Polarity} (t : Ty (Fin n) p) : OrderedView a b t := by
  apply Ty.rec
    (motive_1 := fun _ ty => OrderedView a b ty)
    (motive_2 := fun _ fs => OrderedView a b (.record fs)) (t := t)
  case param =>
    intro p i
    cases p
    · exact pos i
    · exact neg i
  case int | bool | unit | never | any =>
    intro p
    cases p <;> exact fun _ _ _ given => given
  case nominal =>
    intro p family
    cases p <;> exact fun _ _ _ given => given
  case arrow =>
    intro p i o input output
    cases p <;> exact DemandContainment.arrows input output
  case union =>
    intro x y lx ry c k q seen
    obtain ⟨l,r⟩ := (DemandContainment.union_probe _ _ _ _ _).mp seen
    exact (DemandContainment.union_probe _ _ _ _ _).mpr ⟨lx c k q l,ry c k q r⟩
  case inter =>
    intro x y lx ry c k q seen
    rcases (Order.demand_inter_probes c _ _ k q).mp seen with l | r
    · exact (Order.demand_inter_probes c _ _ k q).mpr (.inl (lx c k q l))
    · exact (Order.demand_inter_probes c _ _ k q).mpr (.inr (ry c k q r))
  case record => intro p fields ih; exact ih
  case nil => intro p; cases p <;> exact fun _ _ _ given => given
  case cons =>
    intro p label x tail head rest
    cases p <;> exact includes_cons label head rest

def mostProducer {n : Nat} : Assignment n
  | .producer,_ => .never
  | .demand,_ => .any

def leastProducer {n : Nat} : Assignment n
  | .producer,_ => .any
  | .demand,_ => .never

private theorem any_has_least_observations {p : Polarity} (t : Ty Empty p) :
    Includes .any t := by
  intro c k q given
  cases k <;> cases q <;> first | exact CastExtension.triv _ _ _ | contradiction

theorem most_view {n : Nat} (a : Assignment n) {p : Polarity} (t : Ty (Fin n) p) :
    OrderedView a mostProducer t :=
  signed_substitution a mostProducer (fun _ c k q _ => FunctionOrder.neverProbe c k q)
    (fun i => any_has_least_observations (a .demand i)) t

theorem least_view {n : Nat} (a : Assignment n) {p : Polarity} (t : Ty (Fin n) p) :
    OrderedView leastProducer a t :=
  signed_substitution leastProducer a (fun i => any_has_least_observations (a .producer i))
    (fun _ c k q _ => FunctionOrder.neverProbe c k q) t

theorem extreme_below {n : Nat} (a : Assignment n) (p q : Ty (Fin n) .producer)
    (held : (Fact.below p q).holds a) :
    Subtype (p.subst mostProducer) (q.subst leastProducer) :=
  Order.subtype_trans (FunctionOrder.subtype_of_probes (most_view a p))
    (Order.subtype_trans held (FunctionOrder.subtype_of_probes (least_view a q)))

theorem extreme_accepts {n : Nat} (a : Assignment n)
    (p : Ty (Fin n) .producer) (q : Ty (Fin n) .demand) (held : (Fact.accepts p q).holds a) :
    Accepts CastTable.empty (p.subst mostProducer) (q.subst mostProducer) := by
  intro k probe observed
  exact most_view a p CastTable.empty k probe (held k probe (most_view a q CastTable.empty k probe observed))

theorem extreme_empty_below {n : Nat} (a : Assignment n) (p q : Ty (Fin n) .producer)
    (held : (Fact.emptyBelow p q).holds a) (d : Demand)
    (known : Accepts CastTable.empty (q.subst leastProducer) d) :
    Accepts CastTable.empty (p.subst mostProducer) d := by
  intro k probe observed
  have passed := held d (fun i probe required => least_view a q CastTable.empty i probe (known i probe required))
  exact most_view a p CastTable.empty k probe (passed k probe observed)

end Yulang.Goal.ConstraintLanguage

namespace Yulang.Goal.ConstraintLanguage

private theorem closed_below_negative (s t : MonoTy)
    (no : RecordDecision.check s t = some false) : ¬ Subtype s t := by
  by_cases within : RecordDecision.supported t = true
  · intro sub
    have ok := (RecordDecision.check_exact s t within).mpr sub
    rw [no] at ok
    contradiction
  · have outside : ¬ RecordDecision.rawSupported (ArrowUnion.prepare t) = true := within
    simp [RecordDecision.check,outside] at no

private def missingRecord {n : Nat} {q : Polarity} (x : Ty (Fin n) .producer)
    (y : Ty (Fin n) q) : Bool :=
  match x,y with
  | .record source,.record target => missingVisible source target
  | _,_ => false

/-- Test necessary extremal restrictions without assigning these extreme
types to the original variables. Failure to find a conflict is inconclusive. -/
def blocks {n : Nat} : Fact n → Bool
  | .below x y =>
    missingRecord x y ||
      RecordDecision.check (x.subst mostProducer) (y.subst leastProducer) == some false
  | .accepts x y =>
    missingRecord x y || !GroundCheck.accepts (x.subst mostProducer) (y.subst mostProducer)
  | .emptyBelow x y =>
    let target := y.subst leastProducer
    let witness := PolarView.demandView target
    GroundCheck.accepts target witness && !GroundCheck.accepts (x.subst mostProducer) witness
  | _ => false

private theorem missing_subtype {n : Nat} (a : Assignment n)
    {x y : Ty (Fin n) .producer} (absent : missingRecord x y = true) :
    ¬ (Fact.below x y).holds a := by
  unfold missingRecord at absent
  split at absent
  · intro valid
    have no := (record_below_exact a _ _).mp valid |>.1
    rw [no] at absent
    contradiction
  · contradiction

private theorem missing_accepts {n : Nat} (a : Assignment n)
    {x : Ty (Fin n) .producer} {y : Ty (Fin n) .demand} (absent : missingRecord x y = true) :
    ¬ (Fact.accepts x y).holds a := by
  unfold missingRecord at absent
  split at absent
  · intro valid
    have no := (record_accepts_exact a _ _).mp valid |>.1
    rw [no] at absent
    contradiction
  · contradiction

theorem blocks_sound {n : Nat} (a : Assignment n) {f : Fact n} (hit : blocks f = true) :
    ¬ f.holds a := by
  unfold blocks at hit
  split at hit
  · rename_i x y
    rcases Bool.or_eq_true_iff.mp hit with missing | incompatible
    · exact missing_subtype a missing
    · exact fun h => closed_below_negative _ _ (eq_of_beq incompatible) (extreme_below a x y h)
  · rename_i x y
    rcases Bool.or_eq_true_iff.mp hit with missing | incompatible
    · exact missing_accepts a missing
    · intro h
      have yes := (GroundCheck.accepts_iff _ _).mpr (extreme_accepts a x y h)
      simp [yes] at incompatible
  · rename_i x y
    obtain ⟨target,source⟩ := Bool.and_eq_true_iff.mp hit
    intro h
    have yes := (GroundCheck.accepts_iff _ _).mpr
      (extreme_empty_below a x y h _ ((GroundCheck.accepts_iff _ _).mp target))
    simp [yes] at source
  · contradiction

def detectsConflict (s : Scheme) : Bool :=
  (saturate s).any blocks

theorem detectsConflict_sound (s : Scheme) (hit : detectsConflict s = true) :
    ¬ ∃ t, s.Instance t := by
  rintro ⟨t,inhabits⟩
  obtain ⟨a,model,_⟩ := (saturate_instance_exact s t).mp inhabits
  obtain ⟨f,found,no⟩ := List.any_eq_true.mp hit
  exact blocks_sound a no (model f found)

end Yulang.Goal.ConstraintLanguage
namespace Yulang.Goal.ConstraintLanguage

theorem propagation_monotone {n : Nat} {xs ys : List (Fact n)}
    (sub : ∀ f ∈ xs, f ∈ ys) : ∀ f ∈ propagation xs, f ∈ propagation ys := by
  intro f mem
  obtain ⟨x,inXs,why⟩ := List.mem_flatMap.mp mem
  apply List.mem_flatMap.mpr
  refine ⟨x,sub x inXs,?_⟩
  rcases List.mem_append.mp why with unary | binary
  · exact List.mem_append_left _ unary
  · obtain ⟨y,also,combined⟩ := List.mem_flatMap.mp binary
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨y,sub y also,combined⟩)

/-- A finite least closed set for these rules, not a least assignment. -/
theorem least_closed_set (s : Scheme) (other : List (Fact s.parameters))
    (seeds : ∀ f ∈ facts s, f ∈ other)
    (closed : ∀ f ∈ propagation other, f ∈ other) :
    ∀ f ∈ saturate s, f ∈ other :=
  ConstraintWorklist.preserves propagation (catalog (alphabet s)) (facts s)
    (fun f => f ∈ other) seeds (fun _ subset f derived => closed f (propagation_monotone subset f derived))

def Part.closed {n : Nat} : Part n → Bool
  | .pos p => (CloseWrittenType.close p).isSome
  | .neg d => (CloseWrittenType.close d).isSome

/-- The lower and upper lists retain original directions and comparison
modes. A closed endpoint must be independently readable with no assignment. -/
structure Boundary (n : Nat) where
  fromClosed : List (Fact n)
  toClosed : List (Fact n)

def boundary {n : Nat} (state : List (Fact n)) (slot : Part n) : Boundary n :=
  ⟨state.filter (fun f => (f.right == slot) && f.left.closed),
    state.filter (fun f => (f.left == slot) && f.right.closed)⟩

def producerBoundary (s : Scheme) (i : Fin s.parameters) : Boundary s.parameters :=
  boundary (saturate s) (.pos (.param i))

def demandBoundary (s : Scheme) (i : Fin s.parameters) : Boundary s.parameters :=
  boundary (saturate s) (.neg (.param i))

theorem fromClosed_exact {n : Nat} (state : List (Fact n)) (slot : Part n) (f : Fact n) :
    f ∈ (boundary state slot).fromClosed ↔ f ∈ state ∧ f.right = slot ∧ f.left.closed = true := by
  simp [boundary]

theorem toClosed_exact {n : Nat} (state : List (Fact n)) (slot : Part n) (f : Fact n) :
    f ∈ (boundary state slot).toClosed ↔ f ∈ state ∧ f.left = slot ∧ f.right.closed = true := by
  simp [boundary]

theorem boundary_holds (s : Scheme) (a : Assignment s.parameters) (p : Part s.parameters)
    (original : Model (facts s) a) :
    Model (boundary (saturate s) p).fromClosed a ∧
    Model (boundary (saturate s) p).toClosed a := by
  have verified := (saturate_model_exact s a).mpr original
  exact ⟨fun f used => verified f ((fromClosed_exact _ _ _).mp used).1,
    fun f used => verified f ((toClosed_exact _ _ _).mp used).1⟩

end Yulang.Goal.ConstraintLanguage
namespace Yulang.Goal.ConstraintLanguage

private theorem empty_arrow_acceptance {i j : Demand} {u v : MonoTy}
    (domain : ∀ arg, Accepts CastTable.empty arg j → Accepts CastTable.empty arg i)
    (result : ∀ d, Accepts CastTable.empty v d → Accepts CastTable.empty u d)
    (test : Demand) (seen : Accepts CastTable.empty (.arrow j v) test) :
    Accepts CastTable.empty (.arrow i u) test := by
  cases test with
  | param x => exact nomatch x
  | any => exact FunctionOrder.acceptsAny _ _
  | never => exact False.elim (seen 0 .int True.intro)
  | int => exact False.elim (seen 0 .int (Or.inl rfl))
  | bool => exact False.elim (seen 0 .bool (Or.inl rfl))
  | unit => exact False.elim (seen 0 .unit (Or.inl rfl))
  | nominal family => exact False.elim (seen 0 (.nominal family) (Or.inl rfl))
  | record row => exact False.elim (seen 0 .records True.intro)
  | inter l r =>
    obtain ⟨a,b⟩ := (Order.accepts_inter_iff _ _ _ _).mp seen
    exact (Order.accepts_inter_iff _ _ _ _).mpr
      ⟨empty_arrow_acceptance domain result l a,empty_arrow_acceptance domain result r b⟩
  | arrow input output =>
    obtain ⟨fit,returns⟩ := (GraphDemandStructure.arrow_acceptance _ _ _ _).mp seen
    exact (GraphDemandStructure.arrow_acceptance _ _ _ _).mpr ⟨domain _ fit,result _ returns⟩
termination_by sizeOf test

/-- The exact decomposition still owed by saturation: checking producer
arrows at the empty table yields the fixed-empty implication on all
arguments, not the all-cast domain order. -/
theorem empty_arrow_order_iff (i j : Demand) (u v : MonoTy) :
    (∀ d, Accepts CastTable.empty (.arrow j v) d → Accepts CastTable.empty (.arrow i u) d) ↔
      (∀ arg, Accepts CastTable.empty arg j → Accepts CastTable.empty arg i) ∧
      (∀ d, Accepts CastTable.empty v d → Accepts CastTable.empty u d) := by
  constructor
  · intro comparison
    constructor
    · intro arg fit
      have someCall : Accepts CastTable.empty (.arrow j v) (.arrow arg .any) :=
        FunctionOrder.arrow_accepts_intro _ _ _ _ _ fit (FunctionOrder.acceptsAny _ _)
      exact ((GraphDemandStructure.arrow_acceptance _ _ _ _).mp (comparison _ someCall)).1
    · intro d exposed
      have callable : Accepts CastTable.empty (.arrow j v) (.arrow .never d) :=
        FunctionOrder.arrow_accepts_intro _ _ _ _ _ (Order.never_accepts_all_demands _ _) exposed
      exact FunctionOrder.arrow_output _ _ _ _ _ (comparison _ callable)
  · rintro ⟨domain,result⟩
    exact empty_arrow_acceptance domain result

end Yulang.Goal.ConstraintLanguage

namespace Yulang.Goal.ConstraintLanguage

/-- A kernel-reduced regression for the boundary between a closed rule
set and a constructive satisfiability decision. -/
abbrev openDomainGap : Scheme :=
  ⟨2,[.accepts (.arrow .int .bool) (.param 0),
      .subtype (.param 0) (.arrow (.param 1) .bool),
      .accepts .bool (.param 1)],.unit⟩

theorem open_domain_gap_is_not_detected : detectsConflict openDomainGap = false := by decide +kernel

theorem open_domain_gap_has_no_model : ¬ ∃ t, openDomainGap.Instance t := by
  rintro ⟨_t,assign,compatible,allRows,_⟩
  have lower : Accepts CastTable.empty (.arrow .int .bool) (assign .demand 0) := by
    exact allRows (.accepts (.arrow .int .bool) (.param 0)) (by simp [openDomainGap])
  have below : Subtype (assign .producer 0) (.arrow (assign .demand 1) .bool) := by
    exact allRows (.subtype (.param 0) (.arrow (.param 1) .bool)) (by simp [openDomainGap])
  have actual : Accepts CastTable.empty .bool (assign .demand 1) := by
    exact allRows (.accepts .bool (.param 1)) (by simp [openDomainGap])
  let probe : Demand := .arrow .bool .any
  have call : Accepts CastTable.empty (.arrow (assign .demand 1) .bool) probe :=
    FunctionOrder.arrow_accepts_intro _ _ _ _ _ actual (FunctionOrder.acceptsAny _ _)
  have selected : Accepts CastTable.empty (assign .producer 0) probe := below _ _ call
  have impossible : Accepts CastTable.empty (.arrow .int .bool) probe := by
    intro k q checked
    exact lower k q (compatible 0 CastTable.empty k q (selected k q checked))
  have asArgument := (impossible 1 (.call .bool .trivial)
    ⟨fun _ test => test,True.intro⟩).1
  have nope : Probe.holdsAt CastTable.empty 0 (.bool : MonoTy) .int :=
    asArgument .int (Or.inl rfl)
  exact nope.elim (fun neq => by cases neq) False.elim

end Yulang.Goal.ConstraintLanguage
