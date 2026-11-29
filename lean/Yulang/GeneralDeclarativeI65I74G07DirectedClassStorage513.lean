import Yulang.GeneralDeclarativeI65I74G07DirectedClassRelation513

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained lookup tabulate lookup_tabulate)

def directedClassRepresentative513 (names : List Nat) (g : Graph) (a : Nat) : Nat :=
  chooseOriginalAliasRepresentative513 names (sameDirectedClass513 g) a

theorem a_directed_representative_really_belongs_to_the_same_component513
    (names : List Nat) (g : Graph) (a : Nat) :
    sameDirectedClass513 g a (directedClassRepresentative513 names g a) = true := by
  unfold directedClassRepresentative513 chooseOriginalAliasRepresentative513
  cases saved : names.find? (sameDirectedClass513 g a) with
  | none => simp [sameDirectedClass513]
  | some b => exact List.find?_some saved

theorem one_directed_class_has_an_identical_representative_for_every_member513
    (names : List Nat) (g : Graph) (h : DirectedTransitive513 g) (a b : Nat)
    (used : a ∈ names) (linked : sameDirectedClass513 g a b = true) :
    directedClassRepresentative513 names g a = directedClassRepresentative513 names g b := by
  rcases (same_directed_class_is_equality_or_two_nonempty_walks513 g a b).mp linked with equal|twoWays
  · subst b; rfl
  have test (c : Nat) : sameDirectedClass513 g a c = sameDirectedClass513 g b c := by
    by_cases isA : a = c
    · subst c
      simp [sameDirectedClass513,twoWays.1,twoWays.2]
    by_cases isB : b = c
    · subst c
      simp [sameDirectedClass513,twoWays.1,twoWays.2]
    have id (n : Nat) : sameDirectedClass513 g n n = true := by simp [sameDirectedClass513]
    have left := replacing_both_names_by_their_directed_classes_keeps_nonempty_reachability513 g h linked (id c)
    have right := replacing_both_names_by_their_directed_classes_keeps_nonempty_reachability513 g h (id c) linked
    simp [sameDirectedClass513,beq_eq_false_iff_ne.mpr isA,beq_eq_false_iff_ne.mpr isB,left,right]
  have lookupSame := congrArg (fun k => names.find? k) (funext test)
  cases e : names.find? (sameDirectedClass513 g a) with
  | some x =>
    have e' : names.find? (sameDirectedClass513 g b) = some x := lookupSame.symm.trans e
    simp [directedClassRepresentative513,chooseOriginalAliasRepresentative513,e,e']
  | none =>
    have accepted : sameDirectedClass513 g a a = true := by simp [sameDirectedClass513]
    exfalso
    exact List.find?_eq_none.mp e a used accepted

structure DirectedClassTable513 where
  nameToClass : RawAliasRepresentativeTable513
  classNames : List Nat
  classReach : List (Nat × Nat)

def packClosedDirectedRelation513 (pool : List Nat) (g : Graph) : DirectedClassTable513 :=
  let addresses := pool.eraseDups.map fun a => (a,directedClassRepresentative513 pool g a)
  let keys := (addresses.map Prod.snd).eraseDups
  ⟨⟨addresses⟩,keys,tabulate keys g⟩

def DirectedClassTable513.read (t : DirectedClassTable513) : Graph :=
  fun a b => lookup t.classReach (t.nameToClass.lookup a) (t.nameToClass.lookup b)

private theorem lookup_address_map513 (names : List Nat) (f : Nat → Nat) (n : Nat) :
    (names.map fun x => (x,f x)).lookup n = if n ∈ names then some (f n) else none := by
  induction names with
  | nil => rfl
  | cons head tail ih =>
    by_cases matchHead : n = head
    · subst head; simp
    · simp [List.lookup,beq_eq_false_iff_ne.mpr matchHead,matchHead,ih]

private theorem directed_representative_outside_support_is_identity513
    (pool : List Nat) (g : Graph) (whereStored : Contained g pool) (n : Nat) (unused : n ∉ pool) :
    directedClassRepresentative513 pool g n = n := by
  have all : pool.find? (sameDirectedClass513 g n) = none := by
    apply List.find?_eq_none.mpr
    intro m inside accepted
    rcases (same_directed_class_is_equality_or_two_nonempty_walks513 g n m).mp accepted with eq|twoWays
    · exact unused (eq.symm ▸ inside)
    · exact unused (whereStored n m twoWays.1).1
  simp [directedClassRepresentative513,chooseOriginalAliasRepresentative513,all]

theorem a_stored_directed_class_address_matches_the_actual_representative513
    (pool : List Nat) (g : Graph) (whereStored : Contained g pool) (a : Nat) :
    (packClosedDirectedRelation513 pool g).nameToClass.lookup a = directedClassRepresentative513 pool g a := by
  unfold RawAliasRepresentativeTable513.lookup
  simp only [packClosedDirectedRelation513,lookup_address_map513,List.mem_eraseDups]
  by_cases inside : a ∈ pool
  · simp [inside]
  · simp only [inside, ↓reduceIte, Option.getD_none]
    exact (directed_representative_outside_support_is_identity513 pool g whereStored a inside).symm

theorem pack_closed_directed_relation_preserves_all_nonempty_directed_bits513
    (pool : List Nat) (g : Graph) (whereStored : Contained g pool) (compose : DirectedTransitive513 g) :
    (packClosedDirectedRelation513 pool g).read = g := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  let c := directedClassRepresentative513 pool g
  have reps := a_stored_directed_class_address_matches_the_actual_representative513 pool g whereStored
  have equal : g a b = g (c a) (c b) :=
    replacing_both_names_by_their_directed_classes_keeps_nonempty_reachability513 g compose
      (a_directed_representative_really_belongs_to_the_same_component513 pool g a)
      (a_directed_representative_really_belongs_to_the_same_component513 pool g b)
  have retained (x : Nat) (inside : x ∈ pool) :
      c x ∈ (packClosedDirectedRelation513 pool g).classNames := by
    simp only [packClosedDirectedRelation513,List.mem_eraseDups,List.map_map,List.mem_map,Function.comp_apply]
    exact ⟨x,inside,rfl⟩
  change lookup (tabulate (packClosedDirectedRelation513 pool g).classNames g)
    ((packClosedDirectedRelation513 pool g).nameToClass.lookup a)
    ((packClosedDirectedRelation513 pool g).nameToClass.lookup b) = true ↔ g a b = true
  rw [reps a,reps b,lookup_tabulate]
  exact ⟨fun yes => equal.trans yes.2.2,fun yes =>
    ⟨retained a (whereStored a b yes).1,retained b (whereStored a b yes).2,equal.symm.trans yes⟩⟩

theorem packed_directed_closure_has_one_address_per_actual_name513
    (pool : List Nat) (g : Graph) :
    (packClosedDirectedRelation513 pool g).nameToClass.addresses.length = pool.eraseDups.length := by
  simp [packClosedDirectedRelation513]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
