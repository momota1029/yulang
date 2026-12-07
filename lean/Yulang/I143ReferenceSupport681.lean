import Yulang.I143StableTagSupport681

/-! Finite external references suffice for the whole support of a
finite recursive block. Internal cycles are handled by depth induction,
never by a recursion through unfolding. -/
namespace Yulang.I143.C681.ReferenceSupport

open Common (Row)
open CommonSyntax (Layer Graph)
open Rectangles (T)
open AdaptiveTags (tags)
open StableTagSupport (layerTags)

def refs : Layer Row ι → List ι
  | .union a b | .inter a b => refs a ++ refs b
  | .pair a b | .arrow a _ b _ => [a,b]
  | .record _ a b => a :: refs b
  | .recordDefault _ a b => b :: refs a
  | .variant _ a => [a]
  | .mask _ a => refs a
  | _ => []

theorem eval (l : Layer Row ι) (d : Nat) (a : ι → T) (S : List Nat)
    (heads : layerTags l ⊆ S) (children : ∀ j ∈ refs l, tags (a j) ⊆ S) :
    tags (l.evalAt d a) ⊆ S := by
  induction l with
  | union l r hl hr =>
    intro k found
    rcases List.mem_append.mp found with yes | other
    · exact hl (fun _ m => heads (List.mem_append_left _ m))
        (fun j m => children j (List.mem_append_left _ m)) yes
    · exact hr (fun _ m => heads (List.mem_append_right _ m))
        (fun j m => children j (List.mem_append_right _ m)) other
  | inter l r hl hr =>
    intro k found
    rcases List.mem_append.mp found with yes | other
    · exact hl (fun _ m => heads (List.mem_append_left _ m))
        (fun j m => children j (List.mem_append_left _ m)) yes
    · exact hr (fun _ m => heads (List.mem_append_right _ m))
        (fun j m => children j (List.mem_append_right _ m)) other
  | pair l r =>
    intro k found
    rcases List.mem_append.mp found with m | m
    · exact children l List.mem_cons_self m
    · exact children r (List.mem_cons_of_mem _ List.mem_cons_self) m
  | variant label p =>
    intro k found
    rcases List.mem_cons.mp found with rfl | sub
    · exact heads List.mem_cons_self
    · exact children p List.mem_cons_self sub
  | record label p rest ih =>
    intro k found
    rcases List.mem_append.mp found with m | m
    · exact children p List.mem_cons_self m
    · exact ih heads (fun j mem => children j (List.mem_cons_of_mem _ mem)) m
  | recordDefault label source fallback ih =>
    cases d with
    | zero => exact ih heads (fun j mem => children j (List.mem_cons_of_mem _ mem))
    | succ d =>
      intro k found
      rcases List.mem_append.mp found with m | m
      · exact ih heads (fun j mem => children j (List.mem_cons_of_mem _ mem)) m
      · exact children fallback List.mem_cons_self m
  | arrow arg ri result ro =>
    intro k found
    rcases List.mem_append.mp found with m | m
    · exact children arg List.mem_cons_self m
    · exact children result (List.mem_cons_of_mem _ List.mem_cons_self) m
  | mask m body ih => exact ih heads children
  | base | bottom | top | emptyRecord | exactEmpty => intro k found; cases found

def finiteState (g : Graph Row ι) (s : ι) : Prop :=
  ∃ S : List Nat, ∀ d, tags (CommonSyntax.observe g d s) ⊆ S

def finiteRef (g : Graph Row ι) : Nat ⊕ ι → Prop
  | .inl _ => True
  | .inr s => finiteState g s

def captured (g : Graph Row ι) (l : Layer Row ι) : Prop :=
  ∀ s ∈ refs l, finiteState g s

def blockLayer (g : Graph Row ι) (l : Layer Row (Nat ⊕ ι)) : Prop :=
  ∀ s ∈ refs l, finiteRef g s

def capturedBody (g : Graph Row ι) (body : List (Layer Row (Nat ⊕ ι))) : Prop :=
  ∀ l ∈ body, blockLayer g l

private theorem assemble (ls : List β) (A : β → List Nat → Prop)
    (larger : ∀ x S B, S ⊆ B → A x S → A x B)
    (every : ∀ x ∈ ls, ∃ S, A x S) : ∃ S, ∀ x ∈ ls, A x S := by
  induction ls with
  | nil => exact ⟨[],fun x m => False.elim (List.not_mem_nil m)⟩
  | cons x rest ih =>
    obtain ⟨M,one⟩ := every x List.mem_cons_self
    obtain ⟨N,later⟩ := ih (fun y mem => every y (List.mem_cons_of_mem _ mem))
    refine ⟨M++N,?_⟩
    intro y found
    rcases List.mem_cons.mp found with rfl | m
    · exact larger _ _ _ (fun _ m => List.mem_append_left _ m) one
    · exact larger _ _ _ (fun _ m => List.mem_append_right _ m) (later y m)

theorem captured_finite (g : Graph Row ι) (l : Layer Row ι) (finite : captured g l) :
    ∃ S : List Nat, ∀ d, tags (l.evalAt d (CommonSyntax.observe g d)) ⊆ S := by
  let A := fun x S => ∀ d, tags (CommonSyntax.observe g d x) ⊆ S
  obtain ⟨K,found⟩ := assemble (refs l) A
    (fun _ _ _ sub h d _ tag => sub (h d tag)) finite
  refine ⟨layerTags l ++ K,?_⟩
  intro d
  exact eval l d _ _ (fun _ h => List.mem_append_left _ h)
    (fun j jm _ h => List.mem_append_right _ (found j jm d h))

theorem node_finite (g : Graph Row ι) (s : ι) (h : captured g (g s)) : finiteState g s := by
  obtain ⟨S,supp⟩ := captured_finite g (g s) h
  refine ⟨S,?_⟩
  intro d
  cases d with
  | zero => intro _ mem; cases mem
  | succ d => exact supp d

/-- Only finitely many external states in the stored body are needed.
The unfolding function is used just in a one-depth induction. -/
theorem block_finite (g : Graph Row ι) (body : List (Layer Row (Nat ⊕ ι)))
    (internal : Nat → ι)
    (unfolds : ∀ i, g (internal i) = (body[i]?.getD .bottom).map (Sum.elim internal id))
    (outer : capturedBody g body) (start : Nat) : finiteState g (internal start) := by
  let A := fun x : Nat ⊕ ι => fun S : List Nat =>
    ∀ d, tags (Sum.elim (fun _ => (.bottom : T)) (CommonSyntax.observe g d) x) ⊆ S
  have witnesses : ∀ x ∈ body.flatMap refs, ∃ S, A x S := by
    intro x found
    obtain ⟨l,lm,xm⟩ := List.mem_flatMap.mp found
    have known := outer l lm x xm
    cases x with
    | inl i => exact ⟨[],fun d _ h => False.elim (List.not_mem_nil h)⟩
    | inr x => exact known
  obtain ⟨K,uses⟩ := assemble (body.flatMap refs) A
    (fun _ _ _ sub before d _ h => sub (before d h)) witnesses
  let S := body.flatMap layerTags ++ K
  refine ⟨S,?_⟩
  have all (d : Nat) (i : Nat) : tags (CommonSyntax.observe g d (internal i)) ⊆ S := by
    induction d generalizing i with
    | zero => intro _ mem; cases mem
    | succ d ih =>
      rw [CommonSyntax.observe,unfolds,CommonSyntax.Layer.evalAt_map]
      cases eq : body[i]? with
      | none => intro _ h; cases h
      | some l =>
        have lm : l ∈ body := List.mem_of_getElem? eq
        simp only [Option.getD_some]
        apply eval l d _ S
        · intro k got
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l,lm,got⟩)
        · intro name found
          cases name with
          | inl k => exact ih k
          | inr ext =>
            intro j tag
            exact List.mem_append_right _
              (uses (.inr ext) (List.mem_flatMap.mpr ⟨l,lm,found⟩) d tag)
  exact fun d => all d start

end Yulang.I143.C681.ReferenceSupport
