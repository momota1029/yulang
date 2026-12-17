import Yulang.ReturnedVisibility

/-!
§5.4 and §10.3. Driver::callback takes windows newest first. Only live
scopes participate in this crossing. The second test, omitting Glob,
is an optimization of transport on that restricted history.

The Rust projection supplies the scope identifiers and the Glob tags.
As in Transfer, a scope identifier indexes its permission. We require
that every live tag claiming Glob denotes a grant on all parents.
No distinctness of identifiers, coordinates or list entries is assumed.
This does not prove that source execution produces the supplied live set,
that the projected grants are correct, or that deleting an inactive
window from the closure's own history would be sound.
-/
namespace Yulang.BoundarySelection

open Directed OperationalTyping ReturnedVisibility.Transfer
open HigherOrder (Direction)
open OperationalTransport (request value tree)
open DirectedHigherOrder (mapBoth mapBoth_identity)
open UnifiedInference.SignedHandler (cross back cross_back back_cross)

/-- The flag is the enum test for Glob, not permission on one parent. -/
abbrev Windows := List (Nat × Bool)

def select (live : List Nat) (history : Windows) : List Nat :=
  (history.filter (fun w => live.contains w.1 && !w.2)).map Prod.fst

/-- The unoptimized path keeps every live window, including Glob. -/
def active (live : List Nat) (history : Windows) : List Nat :=
  (history.filter (fun w => live.contains w.1)).map Prod.fst

theorem select_eq (live : List Nat) (history : Windows) :
    select live history = active live (history.filter fun w => !w.2) := by
  simp [select, active, List.filter_filter, Bool.and_comm]

/-- The order is that of the window chain. Repeating a scope in the
chain repeats the crossing whenever that scope is live. -/
theorem select_count (live : List Nat) (history : Windows) (i : Nat) :
    (select live history).count i =
      if i ∈ live then history.count (i, false) else 0 := by
  induction history with
  | nil => simp [select]
  | cons w ws ih =>
    rcases w with ⟨j, g⟩
    by_cases same : j = i
    · subst j
      by_cases present : i ∈ live <;> cases g <;>
        simp [select, present] at ih ⊢ <;> exact ih
    · by_cases present : j ∈ live <;> cases g <;>
        simp [select, present, same] at ih ⊢ <;> exact ih

variable {n : Nat} {Key Atom : Type} {s a b : Shape}

theorem glob_request (i : Fin n) (d : Direction) :
    request (Key := Key) i allowAll d = id := by
  funext o
  cases d <;> simp [request, DirectedHigherOrder.requestTransport, protect,
    release, shift, allowAll]

theorem glob_value (i : Fin n) (d : Direction) :
    value (Key := Key) (Atom := Atom) i allowAll s d = id := by
  induction s generalizing d with
  | atom => rfl
  | pair a b ha hb =>
    funext v
    simp only [value, ha d, hb d, id_eq]
    rfl
  | arrow a b ha hb =>
    funext f t
    simp only [value, glob_request, ha d.opposite, hb d, mapBoth_identity, id_eq]

theorem glob_tree (i : Fin n) (d : Direction) (t : Tree n Key Atom s) :
    tree i allowAll s d t = t := by
  rw [tree, glob_request, glob_value, mapBoth_identity]


/-- Each omitted scope on the restricted path acts as the identity.
The relation retains the order and multiplicity of all other scopes. -/
inductive DropsGlob (grant : Nat → Permission Key) : List Nat → List Nat → Prop
  | nil : DropsGlob grant [] []
  | keep {xs ys} (i : Nat) : DropsGlob grant xs ys → DropsGlob grant (i :: xs) (i :: ys)
  | omitAll {xs ys i} : grant i = allowAll → DropsGlob grant xs ys → DropsGlob grant xs (i :: ys)

variable {grant : Nat → Permission Key} {live : List Nat} {history : Windows}

def Faithful (grant : Nat → Permission Key) (live : List Nat) (history : Windows) : Prop :=
  ∀ i, i ∈ live → (i, true) ∈ history → ∀ k, grant i k = true

theorem restrict (h : Faithful grant live history) :
    DropsGlob grant (select live history) (active live history) := by
  induction history with
  | nil => exact .nil
  | cons w ws ih =>
    rcases w with ⟨i, glob⟩
    have tail := ih (fun j hj hw => h j hj (List.mem_cons_of_mem _ hw))
    by_cases present : i ∈ live
    · cases glob
      · simpa [select, active, present] using DropsGlob.keep i tail
      · have ok : grant i = allowAll := funext (h i present (by simp))
        simpa [select, active, present] using DropsGlob.omitAll ok tail
    · simpa [select, active, present] using tail

variable {xs ys : List Nat} (coord : Nat → Fin n)

theorem DropsGlob.values (h : DropsGlob grant xs ys)
    (d : Direction) (v : Value n Key Atom s) :
    wrap coord grant d xs v = wrap coord grant d ys v := by
  unfold wrap
  induction h with
  | nil => rfl
  | keep _ _ ih => rw [List.foldr_cons, List.foldr_cons, ih]
  | omitAll ok _ ih => rw [List.foldr_cons, ok, glob_value, id_eq, ih]

theorem DropsGlob.reversed (h : DropsGlob grant xs ys)
    (d : Direction) (v : Value n Key Atom s) :
    wrap coord grant d xs.reverse v = wrap coord grant d ys.reverse v := by
  unfold wrap
  induction h generalizing v with
  | nil => rfl
  | keep _ _ ih => simp only [List.reverse_cons, List.foldr_append]; exact ih _
  | omitAll ok _ ih =>
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil,
      ok, glob_value, id_eq]
    exact ih _

theorem DropsGlob.forward (h : DropsGlob grant xs ys) :
    cross (guards coord grant xs) = cross (guards coord grant ys) := by
  funext o
  induction h with
  | nil => rfl
  | keep i _ ih =>
    exact congrArg (protect (coord i) (grant i)) ih
  | @omitAll xs ys i ok _ ih =>
    change _ = request (coord i) (grant i) .guard (cross (guards coord grant ys) o)
    rw [ok, glob_request]
    exact ih

theorem DropsGlob.backward (h : DropsGlob grant xs ys) :
    back (guards coord grant xs) = back (guards coord grant ys) := by
  funext o
  calc
    _ = back (guards coord grant ys)
        (cross (guards coord grant ys) (back (guards coord grant xs) o)) :=
      (back_cross _ _).symm
    _ = _ := by rw [← h.forward coord, cross_back]

/-- Both signed request actions and both latent value actions agree.
The state itself can differ because a neutral entry is absent. No
statement about syntactic equality of stored credits is needed. -/
theorem transfer (h : Faithful grant live history) (st : State)
    (v : Value n Key Atom s) (o : Occurrence n Key) :
    let ids := select live history
    let all := active live history
    cross (guards coord grant ids) o = cross (guards coord grant all) o ∧
    back (guards coord grant ids) o = back (guards coord grant all) o ∧
    denote coord grant (result ids st) v = denote coord grant (result all st) v ∧
    denote coord grant (argument ids st) v = denote coord grant (argument all st) v := by
  have drop := restrict h
  refine ⟨congrFun (drop.forward coord) o, congrFun (drop.backward coord) o, ?_, ?_⟩
  · rw [result_exact, result_exact]
    exact drop.values coord _ _
  · rw [argument_exact, argument_exact]
    exact drop.reversed coord _ _

/-- A function wrapped at every live crossing can be invoked using
only the selected barriers on both sides. This includes the immediate
request trees as well as the argument and result values. -/
theorem call (h : Faithful grant live history)
    (f : Value n Key Atom (.arrow a b)) (t : Tree n Key Atom a) :
    let ids := select live history
    denote coord grant ⟨active live history, []⟩ f t =
      mapBoth (cross (guards coord grant ids)) (denote coord grant (result ids empty))
        (f (mapBoth (back (guards coord grant ids))
          (denote coord grant (argument ids empty)) t)) := by
  have eq := (restrict h).values coord .guard f
  change wrap coord grant .guard (active live history) f t = _
  rw [← eq]
  exact ReturnedVisibility.Transfer.call coord grant (select live history) f t

end Yulang.BoundarySelection
