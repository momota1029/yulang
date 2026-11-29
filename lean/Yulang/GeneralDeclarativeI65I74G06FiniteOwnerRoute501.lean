import Yulang.GeneralDeclarativeI65I74G06PacketSupport501

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (Available Supported restriction backed_iff)
open GeneralDeclarativeLowerKnown321 (Tag Knows constructorTag)
open GeneralDeclarativeBounds319 (Bound)

def g06OriginOwners501 : GeneralDeclarativeOrigins321.Origin → List Nat
  | .source => []
  | .output owner => [owner]

theorem g06_an_origin_is_available_exactly_when_its_owners_are_complete501
    (done : Nat → Prop) (origin : GeneralDeclarativeOrigins321.Origin) :
    Available done origin ↔ ∀ owner ∈ g06OriginOwners501 origin, done owner := by
  cases origin with
  | source =>
    exact ⟨fun _ => by simp [g06OriginOwners501],fun _ => .source⟩
  | output owner =>
    constructor
    · intro haveOrigin n belongs
      have h : n = owner := List.mem_singleton.mp belongs
      cases h
      cases haveOrigin with
      | completed yes => exact yes
    · intro all
      exact .completed (all owner List.mem_cons_self)

/-- This route counts obligations from independently supplied declarations
of provenance. In particular, it does not import the physical release table. -/
inductive G06OwnerAlias501 (normal : GeneralDeclarativeHead320.State)
    (derived : Equation → GeneralDeclarativeOrigins321.Origin → Prop) : Nat → Nat → List Nat → Prop where
  | bounds : Bound normal.normal a b → Bound normal.normal b a → G06OwnerAlias501 normal derived a b []
  | forward : derived ⟨a,.variable b⟩ o → G06OwnerAlias501 normal derived a b (g06OriginOwners501 o)
  | backward : derived ⟨b,.variable a⟩ o → G06OwnerAlias501 normal derived a b (g06OriginOwners501 o)
  | trans : G06OwnerAlias501 normal derived a b first → G06OwnerAlias501 normal derived b c last →
      G06OwnerAlias501 normal derived a c (first ++ last)

theorem g06_owner_alias_is_sound_when_its_finite_owners_are_complete501
    {s : GeneralDeclarativeHead320.State} {done : Nat → Prop} (p : Supported s done)
    (path : G06OwnerAlias501 s p.derivesFrom a b owners) (all : ∀ owner ∈ owners, done owner) :
    GeneralDeclarativeLowerKnown321.Alias (restriction p) a b := by
  induction path with
  | bounds lr rl => exact .bounds lr rl
  | @forward a b o fromProof =>
    exact .forward ((backed_iff p _).mpr ⟨o,fromProof,
      (g06_an_origin_is_available_exactly_when_its_owners_are_complete501 done o).mpr all⟩)
  | @backward a b o fromProof =>
    exact .backward ((backed_iff p _).mpr ⟨o,fromProof,
      (g06_an_origin_is_available_exactly_when_its_owners_are_complete501 done o).mpr all⟩)
  | trans _ _ left right =>
    exact .trans (left fun owner h => all owner (List.mem_append_left _ h))
      (right fun owner h => all owner (List.mem_append_right _ h))

theorem g06_every_original_supported_alias_has_a_finite_completed_owner_route501
    {s : GeneralDeclarativeHead320.State} {done : Nat → Prop} (p : Supported s done)
    (path : GeneralDeclarativeLowerKnown321.Alias (restriction p) a b) :
    ∃ owners, G06OwnerAlias501 s p.derivesFrom a b owners ∧ ∀ owner ∈ owners, done owner := by
  induction path with
  | bounds lr rl => exact ⟨[],.bounds lr rl,by simp⟩
  | forward row =>
    obtain ⟨o,proved,has⟩ := (backed_iff p _).mp row
    exact ⟨_,.forward proved,
      (g06_an_origin_is_available_exactly_when_its_owners_are_complete501 done o).mp has⟩
  | backward row =>
    obtain ⟨o,proved,has⟩ := (backed_iff p _).mp row
    exact ⟨_,.backward proved,
      (g06_an_origin_is_available_exactly_when_its_owners_are_complete501 done o).mp has⟩
  | trans _ _ left right =>
    obtain ⟨first,pa,da⟩ := left
    obtain ⟨last,pb,db⟩ := right
    refine ⟨first ++ last,.trans pa pb,?_⟩
    intro owner h
    rcases List.mem_append.mp h with own | own
    · exact da owner own
    · exact db owner own

def G06OwnerKnowledge501 (s : GeneralDeclarativeHead320.State) (derived : Equation → GeneralDeclarativeOrigins321.Origin → Prop)
    (site : Nat) (tag : Tag) (owners : List Nat) : Prop :=
  ∃ (row : Equation) (origin : GeneralDeclarativeOrigins321.Origin) (steps : List Nat),
    derived row origin ∧ G06OwnerAlias501 s derived site row.left steps ∧
    constructorTag row.right = some tag ∧ owners = g06OriginOwners501 origin ++ steps

theorem g06_original_lower_knowledge_iff_some_finite_owner_route_is_complete501
    {s : GeneralDeclarativeHead320.State} {done : Nat → Prop} (p : Supported s done)
    (site : Nat) (tag : Tag) :
    Knows (restriction p) site tag ↔
      ∃ owners, G06OwnerKnowledge501 s p.derivesFrom site tag owners ∧ ∀ owner ∈ owners, done owner := by
  constructor
  · rintro ⟨row,present,path,shape⟩
    obtain ⟨origin,derived,yes⟩ := (backed_iff p row).mp present
    obtain ⟨steps,tracked,all⟩ := g06_every_original_supported_alias_has_a_finite_completed_owner_route501 p path
    refine ⟨g06OriginOwners501 origin ++ steps,⟨row,origin,steps,derived,tracked,shape,rfl⟩,?_⟩
    intro owner mem
    rcases List.mem_append.mp mem with own | own
    · exact (g06_an_origin_is_available_exactly_when_its_owners_are_complete501 done origin).mp yes owner own
    · exact all owner own
  · rintro ⟨owners,⟨row,origin,steps,derived,tracked,shape,rfl⟩,all⟩
    have originAvailable := (g06_an_origin_is_available_exactly_when_its_owners_are_complete501 done origin).mpr
      (fun owner own => all owner (List.mem_append_left _ own))
    have path := g06_owner_alias_is_sound_when_its_finite_owners_are_complete501 p tracked
      (fun owner own => all owner (List.mem_append_right _ own))
    exact ⟨row,(backed_iff p row).mpr ⟨origin,derived,originAvailable⟩,path,shape⟩

theorem g06_a_newly_known_lower_has_a_completed_finite_route_with_a_new_owner501
    {s : GeneralDeclarativeHead320.State} {earlier later : Nat → Prop}
    (first : Supported s earlier) (last : Supported s later)
    (same : ∀ row origin, first.derivesFrom row origin ↔ last.derivesFrom row origin)
    (site : Nat) (unknown : ∀ tag, ¬ Knows (restriction first) site tag)
    (known : ∃ tag, Knows (restriction last) site tag) :
    ∃ tag owners, G06OwnerKnowledge501 s last.derivesFrom site tag owners ∧
      (∀ owner ∈ owners, later owner) ∧ ∃ owner ∈ owners, ¬ earlier owner := by
  classical
  obtain ⟨tag,now⟩ := known
  obtain ⟨owners,route,complete⟩ :=
    (g06_original_lower_knowledge_iff_some_finite_owner_route_is_complete501 last site tag).mp now
  have relations : first.derivesFrom = last.derivesFrom := by
    funext row origin
    exact propext (same row origin)
  refine ⟨tag,owners,route,complete,?_⟩
  apply Classical.byContradiction
  intro absent
  apply unknown tag
  apply (g06_original_lower_knowledge_iff_some_finite_owner_route_is_complete501 first site tag).mpr
  refine ⟨owners,relations.symm ▸ route,?_⟩
  exact fun owner own => Classical.byContradiction fun no => absent ⟨owner,own,no⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
