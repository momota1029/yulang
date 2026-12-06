import OperationCoverage667

namespace Dots.I134.C668
open Yulang.Effects Dots.I134.C667

/-- Extensional equality is the kernel's mutual inclusion, not list order
or multiplicity. No operation syntax, handler choice, or source rule is
introduced by this preparation. -/
def Incl (a b : List α) : Prop := ∀ x ∈ a, x ∈ b

def SameRow (a b : List α) : Prop := Incl a b ∧ Incl b a

def Flow {I A : Type} (reach : I → I → Prop) (r : I → List A) : Prop :=
  ∀ i j, reach i j → Incl (r i) (r j)

def Extends {I A : Type} (fixed : I → Option (List A)) (r : I → List A) : Prop :=
  ∀ i a, fixed i = some a → SameRow (r i) a

def Projects {I A B : Type} (f : A → B) (display : I → List B) (r : I → List A) : Prop :=
  ∀ i, SameRow ((r i).map f) (display i)

def FixedOK {I A B : Type} (f : A → B) (reach : I → I → Prop)
    (fixed : I → Option (List A)) (display : I → List B) : Prop :=
  (∀ i a, fixed i = some a → SameRow (a.map f) (display i)) ∧
  ∀ i j a b, reach i j → fixed i = some a → fixed j = some b → Incl a b

/-- For each displayed member at an unfixed source we need one exact
representative, simultaneously admitted at *all* reachable fixed
targets. Pairwise cover in each target does not imply this condition. -/
def SharedChoice {I A B : Type} (f : A → B) (reach : I → I → Prop)
    (fixed : I → Option (List A)) (display : I → List B) : Prop :=
  ∀ i, fixed i = none → ∀ b ∈ display i, ∃ a, f a = b ∧
    ∀ j row, reach i j → fixed j = some row → a ∈ row

theorem lift_necessities {I A B : Type} (f : A → B) (reach : I → I → Prop)
    (fixed : I → Option (List A)) (display : I → List B)
    (lift : I → List A) (flow : Flow reach lift)
    (anchor : Extends fixed lift) (projection : Projects f display lift) :
    Flow reach display ∧ FixedOK f reach fixed display ∧ SharedChoice f reach fixed display := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro i j ij b bin
    obtain ⟨a,ha,e⟩ := List.mem_map.mp ((projection i).2 _ bin)
    exact (projection j).1 _ (List.mem_map.mpr ⟨a,flow i j ij _ ha,e⟩)
  · intro i a p
    have h := anchor i a p
    refine ⟨?_,?_⟩
    · intro b hb
      obtain ⟨x,hx,e⟩ := List.mem_map.mp hb
      exact (projection i).1 _ (List.mem_map.mpr ⟨x,h.2 _ hx,e⟩)
    · intro b hb
      obtain ⟨x,hx,e⟩ := List.mem_map.mp ((projection i).2 _ hb)
      exact List.mem_map.mpr ⟨x,h.1 _ hx,e⟩
  · intro i j a b ij ai bj x hx
    exact (anchor j b bj).1 _ (flow i j ij _ ((anchor i a ai).2 _ hx))
  · intro i _ b hb
    obtain ⟨a,ha,e⟩ := List.mem_map.mp ((projection i).2 _ hb)
    exact ⟨a,e,fun j row ij ea => (anchor j row ea).1 _ (flow i j ij _ ha)⟩

noncomputable def exactSeed {I A B : Type} (f : A → B) (reach : I → I → Prop)
    (fixed : I → Option (List A)) (display : I → List B)
    (shared : SharedChoice f reach fixed display) (i : I) : List A :=
  match eq : fixed i with
  | some row => row
  | none => (display i).attach.map fun b => Classical.choose (shared i eq b.val b.property)

theorem seed_projects {I A B : Type} (f : A → B) (reach : I → I → Prop)
    (fixed : I → Option (List A)) (display : I → List B)
    (ok : FixedOK f reach fixed display) (shared : SharedChoice f reach fixed display)
    (i : I) :
    SameRow ((exactSeed f reach fixed display shared i).map f) (display i) := by
  unfold exactSeed
  split
  · rename_i row anchor
    exact ok.1 i row anchor
  · rename_i eq
    have eq' : ((display i).attach.map (fun b => Classical.choose
      (shared i eq b.val b.property))).map f = display i := by
      rw [List.map_map]
      have same : (f ∘ fun b : {u // u ∈ display i} =>
        Classical.choose (shared i eq b.val b.property)) = Subtype.val := by
        funext b
        exact (Classical.choose_spec (shared i eq b.val b.property)).1
      rw [same]
      simp
    rw [eq']
    exact ⟨fun _ h => h,fun _ h => h⟩

theorem seed_respects_fixed_upper {I A B : Type} (f : A → B) (reach : I → I → Prop)
    (fixed : I → Option (List A)) (display : I → List B)
    (ok : FixedOK f reach fixed display) (shared : SharedChoice f reach fixed display)
    (i j : I) (ij : reach i j) (b : List A) (anchor : fixed j = some b) :
    Incl (exactSeed f reach fixed display shared i) b := by
  unfold exactSeed
  split
  · rename_i row ar
    exact ok.2 i j row b ij ar anchor
  · rename_i eq
    intro a h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact (Classical.choose_spec (shared i eq w.val w.property)).2 j b ij anchor

/-- Canonical construction for the proof: propagate the finite source
seeds along the relation. This enumeration may repeat vertices; duplicates
do not affect extensional inclusion. -/
noncomputable def liftByPropagation {I A : Type} (enumeration : List I)
    (reach : I → I → Prop) [DecidableRel reach] (seed : I → List A) (i : I) : List A :=
  enumeration.flatMap (fun j => if reach j i then seed j else [])

theorem in_propagation {I A : Type} (enumeration : List I)
    (reach : I → I → Prop) [DecidableRel reach] (seed : I → List A) (i : I) (a : A) :
    a ∈ liftByPropagation enumeration reach seed i ↔
      ∃ j ∈ enumeration, reach j i ∧ a ∈ seed j := by
  unfold liftByPropagation
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j,jm,h⟩
    by_cases e : reach j i
    · exact ⟨j,jm,e,by simpa [e] using h⟩
    · simp [e] at h
  · rintro ⟨j,jm,e,h⟩
    exact ⟨j,jm,by simpa [e] using h⟩

theorem lift_suffices {I A B : Type} (enumeration : List I) (all : ∀ i, i ∈ enumeration)
    (f : A → B) (reach : I → I → Prop)
    (refl : ∀ i, reach i i) (trans : ∀ i j k, reach i j → reach j k → reach i k)
    (fixed : I → Option (List A)) (display : I → List B)
    (visible : Flow reach display) (ok : FixedOK f reach fixed display)
    (shared : SharedChoice f reach fixed display) :
    ∃ lift : I → List A, Flow reach lift ∧ Extends fixed lift ∧ Projects f display lift := by
  classical
  let seed := exactSeed f reach fixed display shared
  let lift := liftByPropagation enumeration reach seed
  refine ⟨lift,?_,?_,?_⟩
  · intro i j ij a ha
    obtain ⟨k,km,ki,mem⟩ := (in_propagation _ _ _ _ _).mp ha
    exact (in_propagation _ _ _ _ _).mpr ⟨k,km,trans _ _ _ ki ij,mem⟩
  · intro i row eq
    constructor
    · intro a ha
      obtain ⟨j,_,ji,mem⟩ := (in_propagation _ _ _ _ _).mp ha
      exact seed_respects_fixed_upper _ _ _ _ ok shared j i ji row eq _ mem
    · intro a ha
      apply (in_propagation _ _ _ _ _).mpr
      refine ⟨i,all i,refl i,?_⟩
      unfold seed exactSeed
      split
      · rename_i given e
        have same := Option.some.inj (eq.symm.trans e)
        rw [← same]
        exact ha
      · rename_i e
        rw [eq] at e
        contradiction
  · intro i
    constructor
    · intro b hb
      obtain ⟨a,mem,e⟩ := List.mem_map.mp hb
      obtain ⟨j,_,ji,aj⟩ := (in_propagation _ _ _ _ _).mp mem
      exact visible j i ji _ ((seed_projects _ _ _ _ ok shared j).1 _
        (List.mem_map.mpr ⟨a,aj,e⟩))
    · intro b hb
      obtain ⟨a,aj,e⟩ := List.mem_map.mp ((seed_projects _ _ _ _ ok shared i).2 _ hb)
      exact List.mem_map.mpr ⟨a,(in_propagation _ _ _ _ _).mpr ⟨i,all i,refl i,aj⟩,e⟩

theorem anchored_fiber_lift_exact {I A B : Type} (enumeration : List I)
    (all : ∀ i, i ∈ enumeration) (f : A → B) (reach : I → I → Prop)
    (refl : ∀ i, reach i i) (trans : ∀ i j k, reach i j → reach j k → reach i k)
    (fixed : I → Option (List A)) (display : I → List B) :
    (∃ lift : I → List A, Flow reach lift ∧ Extends fixed lift ∧ Projects f display lift) ↔
    Flow reach display ∧ FixedOK f reach fixed display ∧ SharedChoice f reach fixed display := by
  constructor
  · rintro ⟨lift,x,y,z⟩
    exact lift_necessities _ _ _ _ lift x y z
  · rintro ⟨x,y,z⟩
    exact lift_suffices enumeration all f reach refl trans fixed display x y z

#print axioms lift_necessities
#print axioms seed_projects
#print axioms seed_respects_fixed_upper
#print axioms in_propagation
#print axioms lift_suffices
#print axioms anchored_fiber_lift_exact

end Dots.I134.C668
