import Yulang.GeneralDeclarativeI65I74OriginalG03bFiniteBoundSearch566

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566

abbrev FlagNode := Nat × Bool

/-- Lift the graph into a false and a true phase. An alias cannot flip the
flag; a real structural step sets it to true. -/
def LiftedRun (g : FreshAfterGraph565) (a b : FlagNode) (wire : List ReturnHop565) : Prop :=
  ∃ strict, ListedReturnWalk565 g a.1 b.1 strict wire ∧ (a.2 || strict) = b.2

theorem LiftedRun.cat {g : FreshAfterGraph565} {a b c : FlagNode} {u v : List ReturnHop565}
    (h₁ : LiftedRun g a b u) (h₂ : LiftedRun g b c v) : LiftedRun g a c (u++v) := by
  obtain ⟨i,first,tag₁⟩ := h₁
  obtain ⟨j,last,tag₂⟩ := h₂
  exact ⟨i||j,returnWalk_cat566 first last,(Bool.or_assoc ..).symm.trans (tag₁ ▸ tag₂)⟩

def returnTest (g : FreshAfterGraph565) (a b : FlagNode) (wire : List ReturnHop565) : Bool :=
  match readReturnEnd566 g a.1 wire with
  | none => false
  | some (dst,strict) => decide (dst = b.1 ∧ (a.2 || strict) = b.2)

theorem returnTest_exact (g : FreshAfterGraph565) (a b : FlagNode) (wire : List ReturnHop565) :
    returnTest g a b wire = true ↔ LiftedRun g a b wire := by
  constructor
  · intro h
    unfold returnTest at h
    split at h
    · contradiction
    · rename_i dst flag read
      obtain ⟨rfl,tag⟩ := of_decide_eq_true h
      exact ⟨flag,(readReturnEnd566_exact _ _ _ _ _).mp read,tag⟩
  · rintro ⟨flag,path,tag⟩
    have read := (readReturnEnd566_exact _ _ _ _ _).mpr path
    simp [returnTest,read,tag]

def seedCandidates (g : FreshAfterGraph565) (bounds : WitnessLookup Nat Nat) (a b : Nat) :
    List (List ReturnHop565) :=
  [[]] ++ (List.range g.edges.length).flatMap (fun i => [[.alias i],[.structural i]]) ++
  ((bounds a b).bind (fun u => (bounds b a).map (fun v => [.pairedBounds u v]))).toList

def returnSeed (g : FreshAfterGraph565) (bounds : WitnessLookup Nat Nat) (a b : FlagNode) :
    Option (List ReturnHop565) :=
  (seedCandidates g bounds a.1 b.1).find? (returnTest g a b)

theorem returnSeed_sound (g : FreshAfterGraph565) (bounds : WitnessLookup Nat Nat)
    (a b : FlagNode) (wire : List ReturnHop565)
    (seen : returnSeed g bounds a b = some wire) : LiftedRun g a b wire :=
  (returnTest_exact _ _ _ _).mp (List.find?_some seen)

theorem returnSeed_of_member (g : FreshAfterGraph565) (bounds : WitnessLookup Nat Nat)
    (a b : FlagNode) {wire : List ReturnHop565}
    (member : wire ∈ seedCandidates g bounds a.1 b.1) (good : LiftedRun g a b wire) :
    ∃ w, returnSeed g bounds a b = some w := by
  cases read : returnSeed g bounds a b with
  | some w => exact ⟨w,rfl⟩
  | none =>
    have impossible := List.find?_eq_none.mp read _ member
    simp [(returnTest_exact _ _ _ _).mpr good] at impossible

def ReturnLeaf (g : FreshAfterGraph565) (root : Nat) (a b : FlagNode) : Prop :=
  a.1 ∈ searchNodes g root ∧ b.1 ∈ searchNodes g root ∧
    (a = b ∨ ∃ flag hop, ExactReturnHop566 g a.1 b.1 flag hop ∧ (a.2 || flag) = b.2)

theorem returnSeed_complete (g : FreshAfterGraph565) (root : Nat) (a b : FlagNode)
    (may : ReturnLeaf g root a b) : ∃ wire, returnSeed g (planBounds g root) a b = some wire := by
  obtain ⟨atA,atB,same | ⟨flag,hop,first,tag⟩⟩ := may
  · cases same
    exact returnSeed_of_member _ _ _ _ (by simp [seedCandidates])
      ⟨false,.nil a.1,by simp⟩
  · cases first with
    | @alias i _ _ ord back slot =>
      have range := (List.getElem?_eq_some_iff.mp slot).choose
      have chosen : [.alias i] ∈ seedCandidates g (planBounds g root) a.1 b.1 := by
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr range,by simp⟩
      exact returnSeed_of_member _ _ _ _ chosen ⟨false,.alias slot (.nil _),tag⟩
    | @structural i _ _ ord j slot =>
      have range := (List.getElem?_eq_some_iff.mp slot).choose
      have chosen : [.structural i] ∈ seedCandidates g (planBounds g root) a.1 b.1 := by
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr range,by simp⟩
      exact returnSeed_of_member _ _ _ _ chosen ⟨true,.structural slot (.nil _),tag⟩
    | paired there back =>
      obtain ⟨u,h₁⟩ := planBounds_complete g root a.1 b.1 atA atB there
      obtain ⟨v,h₂⟩ := planBounds_complete g root b.1 a.1 atB atA back
      have chosen : [.pairedBounds u v] ∈ seedCandidates g (planBounds g root) a.1 b.1 := by
        simp [seedCandidates,h₁,h₂]
      exact returnSeed_of_member _ _ _ _ chosen
        ⟨false,.pairedBounds (planBounds_sound g root _ _ atA atB h₁)
          (planBounds_sound g root _ _ atB atA h₂) (.nil _),tag⟩

def liftedNodes (g : FreshAfterGraph565) (root : Nat) : List FlagNode :=
  (searchNodes g root).flatMap (fun n => [(n,false),(n,true)])

theorem liftedNodes_mem (g : FreshAfterGraph565) (root n : Nat) (flag : Bool)
    (known : n ∈ searchNodes g root) : (n,flag) ∈ liftedNodes g root :=
  List.mem_flatMap.mpr ⟨n,known,by cases flag <;> simp⟩

theorem return_through_liftedNodes (g : FreshAfterGraph565) (root : Nat)
    {a b : Nat} {strict : Bool} {wire : List ReturnHop565}
    (path : ListedReturnWalk565 g a b strict wire) :
    ∀ start : Bool, a ∈ searchNodes g root →
      Through (ReturnLeaf g root) (liftedNodes g root) (a,start) (b,start || strict) := by
  induction path with
  | nil n =>
    intro start atA
    simpa using (Through.base (seed := ReturnLeaf g root) (inner := liftedNodes g root)
      ⟨atA,atA,Or.inl (rfl : (n,start) = (n,start))⟩)
  | @alias i a mid b ord back strict tail slot _ ih =>
    intro start atA
    have atMid := (edge_ends_in_searchNodes g root slot).2
    exact .join (liftedNodes_mem g root mid start atMid)
      (.base ⟨atA,atMid,Or.inr ⟨false,.alias i,.alias slot,by simp⟩⟩) (ih start atMid)
  | @pairedBounds a mid b strict u v tail one two _ ih =>
    intro start atA
    have atMid := boundEnd_in_nodes g root atA one
    exact .join (liftedNodes_mem g root mid start atMid)
      (.base ⟨atA,atMid,Or.inr ⟨false,.pairedBounds u v,.paired one two,by simp⟩⟩) (ih start atMid)
  | @structural i a mid b ord j strict tail slot _ ih =>
    intro start atA
    have atMid := (edge_ends_in_searchNodes g root slot).2
    rw [Bool.or_true]
    exact .join (liftedNodes_mem g root mid true atMid)
      (.base ⟨atA,atMid,Or.inr ⟨true,.structural i,.structural slot,by simp⟩⟩) (ih true atMid)

def planLiftedReturns (g : FreshAfterGraph565) (root : Nat) : WitnessLookup FlagNode ReturnHop565 :=
  let nodes := liftedNodes g root
  let bounds := planBounds g root
  tabled nodes (returnSeed g bounds) nodes

theorem planLiftedReturns_sound (g : FreshAfterGraph565) (root : Nat) (a b : FlagNode)
    (atA : a ∈ liftedNodes g root) (atB : b ∈ liftedNodes g root)
    {wire : List ReturnHop565} (seen : planLiftedReturns g root a b = some wire) : LiftedRun g a b wire := by
  rw [planLiftedReturns,tabled_correct _ _ _ (fun _ h => h) _ _ atA atB] at seen
  exact formulas_sound (valid := LiftedRun g) (fun u v => u.cat v) (returnSeed_sound _ _) _ _ _ _ seen

theorem planLiftedReturns_complete_root (g : FreshAfterGraph565) (root : Nat) {wire : List ReturnHop565}
    (path : ListedReturnWalk565 g root root true wire) :
    ∃ result, planLiftedReturns g root (root,false) (root,true) = some result := by
  have atRoot := root_searchNodes g root
  have off := liftedNodes_mem g root root false atRoot
  have on := liftedNodes_mem g root root true atRoot
  rw [planLiftedReturns,tabled_correct _ _ _ (fun _ h => h) _ _ off on]
  exact formulas_complete (returnSeed_complete g root) _ _ _ (return_through_liftedNodes g root path false atRoot)

/-- Optional discovery of a positive wire for the exact original request.
The result is always replayed by the checker. A none is not a language
diagnostic and is not fed into any declaration/typing rule. -/
def findOriginalPositive566 (g : FreshAfterGraph565) (i : Nat) : Option (List ReturnHop565) := do
  let root ← readOriginalRoot566 g i
  let wire ← planLiftedReturns g root (root,false) (root,true)
  if checkOriginalReturn566 g i wire = true then some wire else none

theorem foundOriginalPositive_sound566 (g : FreshAfterGraph565) (i : Nat) {wire : List ReturnHop565}
    (seen : findOriginalPositive566 g i = some wire) : checkOriginalReturn566 g i wire = true := by
  obtain ⟨root,_,tail⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨w,_,pass⟩ := Option.bind_eq_some_iff.mp tail
  split at pass
  · rename_i checked
    cases Option.some.inj pass
    exact checked
  · simp at pass

theorem findOriginalPositive_complete566 (g : FreshAfterGraph565) (i : Nat)
    {wire : List ReturnHop565} (checked : checkOriginalReturn566 g i wire = true) :
    ∃ result, findOriginalPositive566 g i = some result := by
  obtain ⟨q,point,atRequest,path⟩ := (checkOriginalReturn566_exact g i wire).mp checked
  have read := (readOriginalRoot566_exact g i point.center).mpr ⟨q,point,atRequest,rfl⟩
  obtain ⟨w,seen⟩ := planLiftedReturns_complete_root g point.center path
  have atRoot := root_searchNodes g point.center
  obtain ⟨flag,listed,h⟩ := planLiftedReturns_sound _ _ _ _
    (liftedNodes_mem _ _ _ false atRoot) (liftedNodes_mem _ _ _ true atRoot) seen
  have strict : flag = true := h
  subst flag
  have check := (checkOriginalReturn566_exact g i w).mpr ⟨q,point,atRequest,listed⟩
  exact ⟨w,by simp [findOriginalPositive566,read,seen,check,Bind.bind,Option.bind]⟩

theorem findOriginalPositive_exists_iff566 (g : FreshAfterGraph565) (i : Nat) :
    (∃ wire, findOriginalPositive566 g i = some wire) ↔
      ∃ wire, checkOriginalReturn566 g i wire = true :=
  ⟨fun ⟨w,seen⟩ => ⟨w,foundOriginalPositive_sound566 g i seen⟩,
    fun ⟨_,checked⟩ => findOriginalPositive_complete566 g i checked⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566
