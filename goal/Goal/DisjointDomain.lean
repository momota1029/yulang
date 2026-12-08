import Goal.AtomDomain

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.DisjointDomain

inductive Tag where
  | head (h : Head)
  | record
  | call

def probe : Tag → Probe
  | .head h => AtomOrderExact.observes h
  | .record => .records
  | .call => .call .never .trivial

def tags : {p : Polarity} → Ty Empty p → List Tag
  | _,.int => [.head .int]
  | _,.bool => [.head .bool]
  | _,.unit => [.head .unit]
  | _,.nominal f => [.head (.nominal f)]
  | _,.arrow _ _ => [.call]
  | _,.record _ => [.record]
  | _,.never => [.record,.call]
  | _,.inter a b => tags a ++ tags b
  | _,_ => []
termination_by structural _ t => t

def clash : Tag → Tag → Bool
  | .head _,.head _ | .record,.record | .call,.call => false
  | _,_ => true

def disjoint (d : Demand) : Bool :=
  let roots := tags d
  roots.any (fun a => roots.any (clash a))

private def TagsRealized {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .producer => True
  | .demand => ∀ k tag, tag ∈ tags t → (probe tag).holdsAt CastTable.empty k t

private theorem seen {p : Polarity} (t : Ty Empty p) : TagsRealized t := by
  apply Ty.rec (motive_1 := fun _ t => TagsRealized t) (motive_2 := fun _ _ => True) (t := t)
  all_goals try (intros; exact True.intro)
  case param => intro p i; exact nomatch i
  case any => intro p; cases p <;> simp [TagsRealized,tags]
  case int =>
    intro p 
    cases p with
    | producer => exact True.intro
    | demand =>
      intro k a h
      simp [tags] at h
      subst a
      cases k <;> exact Or.inl rfl
  case bool =>
    intro p 
    cases p with
    | producer => exact True.intro
    | demand =>
      intro k a h
      simp [tags] at h
      subst a
      cases k <;> exact Or.inl rfl
  case unit =>
    intro p 
    cases p with
    | producer => exact True.intro
    | demand =>
      intro k a h
      simp [tags] at h
      subst a
      cases k <;> exact Or.inl rfl
  case nominal =>
    intro p n
    cases p with
    | producer => exact True.intro
    | demand =>
      intro k a h
      simp [tags] at h
      subst a
      cases k <;> exact Or.inl rfl
  case record =>
    intro p f _
    cases p with
    | producer => exact True.intro
    | demand =>
      intro k a mem
      simp [tags] at mem
      subst a
      cases k <;> exact True.intro
  case arrow =>
    intro p input result _ _
    cases p with
    | producer => exact True.intro
    | demand =>
      intro k a mem
      simp [tags] at mem
      subst a
      cases k with
      | zero => exact ⟨True.intro,CastExtension.triv CastTable.empty 0 result⟩
      | succ k => exact ⟨fun q _ => FunctionOrder.neverProbe _ k q,CastExtension.triv CastTable.empty (k+1) result⟩
  case never =>
    intro p
    cases p with
    | producer => exact True.intro
    | demand =>
      intro k a mem
      exact FunctionOrder.neverProbe _ _ _
  case inter =>
    intro l r lh rh k a member
    rcases List.mem_append.mp member with inL | inR
    · exact (Order.demand_inter_probes _ _ _ _ _).mpr (.inl (lh k a inL))
    · exact (Order.demand_inter_probes _ _ _ _ _).mpr (.inr (rh k a inR))

abbrev ArgTest := {p : Polarity} → MonoTy → Ty Empty p → Prop

private def Collision (casts : CastTable) (fits : ArgTest) {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ a b, clash a b = true → Probe.step casts fits t (probe a) →
      Probe.step casts fits t (probe b) → ∀ q, Probe.step casts fits t q

private theorem collision (casts : CastTable) (fits : ArgTest) {p : Polarity} (t : Ty Empty p) :
    Collision casts fits t := by
  apply Ty.rec (motive_1 := fun _ t => Collision casts fits t)
    (motive_2 := fun _ _ => True) (t := t)
  all_goals try (intros; exact True.intro)
  case param => intro p i; exact nomatch i
  case never =>
    intro p; cases p with
    | demand => exact True.intro
    | producer => intro a b c seenA seenB q; cases q <;> trivial
  case union =>
    intro l r ihL ihR a b clashBoth seenA seenB q
    have split (x : Tag) (seen : Probe.step casts fits (.union l r) (probe x)) :
        Probe.step casts fits l (probe x) ∧ Probe.step casts fits r (probe x) := by
      cases x with
      | head h => cases h <;> exact seen
      | record | call => exact seen
    have la := ihL a b clashBoth (split a seenA).1 (split b seenB).1 q
    have ra := ihR a b clashBoth (split a seenA).2 (split b seenB).2 q
    cases q <;> first | exact True.intro | exact ⟨la,ra⟩
  case int =>
    intro p 
    cases p with
    | demand => exact True.intro
    | producer =>
      intro a b conflict l r q
      cases a <;> cases b <;> simp_all [clash,probe,AtomOrderExact.observes,Probe.step]
      all_goals rename_i h; cases h <;> simp_all [Probe.step]
  case bool =>
    intro p 
    cases p with
    | demand => exact True.intro
    | producer =>
      intro a b conflict l r q
      cases a <;> cases b <;> simp_all [clash,probe,AtomOrderExact.observes,Probe.step]
      all_goals rename_i h; cases h <;> simp_all [Probe.step]
  case unit =>
    intro p 
    cases p with
    | demand => exact True.intro
    | producer =>
      intro a b conflict l r q
      cases a <;> cases b <;> simp_all [clash,probe,AtomOrderExact.observes,Probe.step]
      all_goals rename_i h; cases h <;> simp_all [Probe.step]
  case any =>
    intro p 
    cases p with
    | demand => exact True.intro
    | producer =>
      intro a b conflict l r q
      cases a <;> cases b <;> simp_all [clash,probe,AtomOrderExact.observes,Probe.step]
      all_goals rename_i h; cases h <;> simp_all [Probe.step]
  case arrow =>
    intro p d r _ _
    cases p with
    | demand => exact True.intro
    | producer =>
      intro a b conflict l r q
      cases a <;> cases b <;> simp_all [clash,probe,AtomOrderExact.observes,Probe.step]
      all_goals rename_i h; cases h <;> simp_all [Probe.step]
  case record =>
    intro p fs _
    cases p with
    | demand => exact True.intro
    | producer =>
      intro a b conflict l r q
      cases a <;> cases b <;> simp_all [clash,probe,AtomOrderExact.observes,Probe.step]
      all_goals rename_i h; cases h <;> simp_all [Probe.step]
  case nominal =>
    intro p n
    cases p with
    | demand => exact True.intro
    | producer =>
      intro a b conflict l r q
      cases a <;> cases b <;> simp_all [clash,probe,AtomOrderExact.observes,Probe.step]
      all_goals rename_i h; cases h <;> simp_all [Probe.step]

/-- At any observation depth a closed producer meeting incompatible
outer shapes at the same time is observationally bottom. This is a
same-cast fact even though two different atomic heads alone are not. -/
theorem universal_from_disjoint (target : Demand) (yes : disjoint target = true)
    (c : CastTable) (k : Nat) (arg : MonoTy)
    (check : ∀ q : Probe, q.holdsAt CastTable.empty k target → q.holdsAt c k arg)
    (q : Probe) : q.holdsAt c k arg := by
  obtain ⟨a,memA,cl⟩ := List.any_eq_true.mp yes
  obtain ⟨b,memB,clashAB⟩ := List.any_eq_true.mp cl
  have aa := check (probe a) (seen target k a memA)
  have bb := check (probe b) (seen target k b memB)
  cases k <;> exact collision c _ arg a b clashAB aa bb q

theorem exact (source target : Demand) (yes : disjoint target = true) :
    ArrowOrderExact.DomainOrder source target := by
  intro casts required before depth q known
  cases depth with
  | zero => cases q <;> exact before 0 _ known
  | succ k =>
    cases q <;> try exact before (k+1) _ known
    case call arg out =>
      have passed := before (k+1) (.call arg out) known
      exact ⟨fun test _ => universal_from_disjoint target yes casts k arg passed.1 test,passed.2⟩

end Yulang.Goal.DisjointDomain
