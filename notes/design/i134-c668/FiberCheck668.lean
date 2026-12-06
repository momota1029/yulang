import AnchoredFlat668

namespace Dots.I134.C668
open Yulang.Effects Dots.I134.C667

def fixedSuccessors {I A : Type} (vertices : List I)
    (reach : I → I → Prop) [DecidableRel reach]
    (fixed : I → Option (List A)) (i : I) : List (List A) :=
  vertices.filterMap (fun j => if reach i j then fixed j else none)

theorem fixed_targets_exact {I A : Type} (vertices : List I)
    (reach : I → I → Prop) [DecidableRel reach] (fixed : I → Option (List A))
    (i : I) (a : List A) :
    a ∈ fixedSuccessors vertices reach fixed i ↔
      ∃ j ∈ vertices, reach i j ∧ fixed j = some a := by
  simp [fixedSuccessors,List.mem_filterMap]

def fits {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → B) (b : B) (upper : List (List A)) (a : A) : Bool :=
  decide (f a = b) && upper.all (fun row => decide (a ∈ row))

theorem fits_exact {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → B) (b : B) (upper : List (List A)) (a : A) :
    fits f b upper a = true ↔ f a = b ∧ ∀ row ∈ upper, a ∈ row := by
  simp [fits,List.all_eq_true]

def pick {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → B) (fallback : B → A) (b : B) : List (List A) → Option A
  | [] => some (fallback b)
  | first::rest => first.find? (fits f b rest)

theorem pick_some_iff_shared_fiber {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → B) (fallback : B → A) (rightInverse : ∀ x, f (fallback x) = x)
    (b : B) (upper : List (List A)) :
    (pick f fallback b upper).isSome = true ↔
    ∃ a, f a = b ∧ ∀ row ∈ upper, a ∈ row := by
  cases upper with
  | nil =>
    simp only [pick,Option.isSome_some,List.not_mem_nil,false_implies,implies_true,and_true,true_iff]
    exact ⟨fallback b,rightInverse b⟩
  | cons first rest =>
    simp only [pick,List.isSome_find?,List.any_eq_true,fits_exact,List.mem_cons,or_imp,forall_and,forall_eq]
    constructor
    · rintro ⟨a,m,h,k⟩
      exact ⟨a,h,m,k⟩
    · rintro ⟨a,h,m,k⟩
      exact ⟨a,m,h,k⟩

def checkChoices {I A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → B) (fallback : B → A) (vertices : List I)
    (reach : I → I → Prop) [DecidableRel reach] (fixed : I → Option (List A))
    (display : I → List B) : Bool :=
  vertices.all fun i =>
    if (fixed i).isSome then true
    else (display i).all fun b => (pick f fallback b (fixedSuccessors vertices reach fixed i)).isSome

theorem choices_check_exact {I A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → B) (fallback : B → A) (rightInverse : ∀ x, f (fallback x) = x)
    (vertices : List I) (all : ∀ i, i ∈ vertices)
    (reach : I → I → Prop) [DecidableRel reach] (fixed : I → Option (List A))
    (display : I → List B) :
    checkChoices f fallback vertices reach fixed display = true ↔ SharedChoice f reach fixed display := by
  constructor
  · intro b i unfixed item h
    have row := List.all_eq_true.mp b i (all i)
    have req := List.all_eq_true.mp (show (display i).all (fun x =>
      (pick f fallback x (fixedSuccessors vertices reach fixed i)).isSome) = true by
        simpa [checkChoices,unfixed] using row) item h
    obtain ⟨a,key,fits⟩ := (pick_some_iff_shared_fiber f fallback rightInverse _ _).mp req
    exact ⟨a,key,fun j r ij eq => fits r ((fixed_targets_exact _ _ _ _ _).mpr ⟨j,all j,ij,eq⟩)⟩
  · intro eligible
    apply List.all_eq_true.mpr
    intro i _
    cases that : fixed i with
    | some row => simp
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
      apply List.all_eq_true.mpr
      intro b hb
      obtain ⟨a,k,inAll⟩ := eligible i that b hb
      apply (pick_some_iff_shared_fiber f fallback rightInverse _ _).mpr
      refine ⟨a,k,?_⟩
      intro r hr
      obtain ⟨j,_,ij,eq⟩ := (fixed_targets_exact _ _ _ _ _).mp hr
      exact inAll j r ij eq

def defaultOperation (op : Op) (o : Occurrence (EffectKey Fam Arg)) :
    Occurrence (OperationKey Fam Op Arg) :=
  ⟨⟨o.key.family,op,o.key.arguments⟩,o.barriers⟩

theorem default_is_section (op : Op) (o : Occurrence (EffectKey Fam Arg)) :
    familyOccurrence (defaultOperation op o) = o := by
  cases o with
  | mk key barriers =>
    cases key
    rfl

def forkChoice (shared : Bool) : Bool :=
  checkChoices familyOccurrence (defaultOperation 0)
    [Node.source,Node.left,Node.right] forkReach (anchored shared) displayed

theorem fork_choice_fails : forkChoice false = false := by decide
theorem fork_choice_passes_after_repair : forkChoice true = true := by decide

#print axioms fixed_targets_exact
#print axioms fits_exact
#print axioms pick_some_iff_shared_fiber
#print axioms choices_check_exact
#print axioms default_is_section
#print axioms fork_choice_fails
#print axioms fork_choice_passes_after_repair

end Dots.I134.C668
