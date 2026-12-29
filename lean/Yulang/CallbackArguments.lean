import Yulang.PureCasts

/-!
# Applying a supplied function to a sequence (§6.5)

A caller supplies an arrow with a resolved input plan and result plan.
The callback may be invoked by another module, over any finite prefix.
Its input plan is retained at supply time. The equations below use the
same plan for each invocation, including across suspensions. The mapped
list of inputs on the right is a specification of the calls. No plan
between the two stored list types is required.

This covers checked pure plans and well-founded request trees in
PureCasts. Selection of the plan, source inference, and realization of
the calls in the register machine are separate obligations.
-/

namespace Yulang.CallbackArguments
open Directed Directed.Computation PureCasts

universe u
variable {n : Nat} {Key Payload Response A B C D E F : Type u}

def collect (f : A → Computation n Key Payload Response C) :
    List A → Computation n Key Payload Response (List C)
  | [] => .pure []
  | x :: xs => (f x).bind fun y => mapValue (List.cons y) (collect f xs)

theorem bind_after_map (c : Computation n Key Payload Response A)
    (g : A → B) (k : B → Computation n Key Payload Response C) :
    (mapValue g c).bind k = c.bind (fun a => k (g a)) := by
  induction c with
  | pure _ => rfl
  | request occurrence payload _ ih =>
      exact congrArg (Computation.request occurrence payload) (funext ih)

theorem map_after_bind (c : Computation n Key Payload Response A)
    (k : A → Computation n Key Payload Response B) (g : B → C) :
    mapValue g (c.bind k) = c.bind (fun a => mapValue g (k a)) := by
  induction c with
  | pure _ => rfl
  | request occurrence payload _ ih =>
      exact congrArg (Computation.request occurrence payload) (funext ih)

/-- Converting components at the use of a callback is extensionally
the same as converting the arguments and results of its calls. -/
theorem collect_wrap (arg : Plan n Key Payload Response B A)
    (out : Plan n Key Payload Response C D)
    (f : A → Computation n Key Payload Response C) (xs : List B) :
    collect (wrap arg out f) xs =
      mapValue (List.map out.value) (collect f (xs.map arg.value)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [collect, wrap_eq_insert, insert_eq_map, bind_after_map, ih,
          List.map_cons, collect, map_after_bind]
      simp only [mapValue_comp, Function.comp_def, List.map_cons]

theorem supplied (arg : Plan n Key Payload Response B A)
    (out : Plan n Key Payload Response C D)
    (f : A → Computation n Key Payload Response C) (xs : List B) :
    ((Plan.arrow arg out).run f).bind (fun g => collect g xs) =
      mapValue (List.map out.value) (collect f (xs.map arg.value)) := by
  rw [arrow_constructs_without_effects, Computation.bind]
  exact collect_wrap arg out f xs

theorem requests (arg : Plan n Key Payload Response B A)
    (out : Plan n Key Payload Response C D)
    (f : A → Computation n Key Payload Response C) (xs : List B) :
    requestTree (collect (wrap arg out f) xs) =
      requestTree (collect f (xs.map arg.value)) := by
  rw [collect_wrap, requestTree, mapValue_comp]
  rfl

theorem bounded_iff (arg : Plan n Key Payload Response B A)
    (out : Plan n Key Payload Response C D)
    (f : A → Computation n Key Payload Response C) (xs : List B) (row : Row n Key) :
    BoundedBy row (collect (wrap arg out f) xs) ↔
      BoundedBy row (collect f (xs.map arg.value)) := by
  rw [collect_wrap]
  exact mapValue_allRequests (fun o => o ∈ row) _ _

theorem bounded_bind (row : Row n Key)
    (c : Computation n Key Payload Response A)
    (k : A → Computation n Key Payload Response B)
    (tail : ∀ a, BoundedBy row (k a)) :
    BoundedBy row (c.bind k) ↔ BoundedBy row c := by
  induction c with
  | pure a => exact iff_of_true (tail a) (bounded_pure row a)
  | request occurrence payload resume ih =>
      simp only [Computation.bind, bounded_request_iff, ih]

/-- Testing all finite invocations recovers precisely the bound on
calls at reachable inputs. The singleton witness needs no response
inhabitant, even when a callback never returns. -/
theorem all_lists_iff (arg : Plan n Key Payload Response B A)
    (out : Plan n Key Payload Response C D)
    (f : A → Computation n Key Payload Response C) (row : Row n Key) :
    (∀ xs, BoundedBy row (collect (wrap arg out f) xs)) ↔
      ∀ x, BoundedBy row (f (arg.value x)) := by
  constructor
  · intro h x
    have one := (bounded_iff arg out f [x] row).mp (h [x])
    rw [List.map_cons, List.map_nil, collect] at one
    rw [bounded_bind] at one
    · exact one
    · intro a
      exact True.intro
  · intro h xs
    apply (bounded_iff arg out f xs row).mpr
    induction xs with
    | nil => exact True.intro
    | cons x xs ih =>
      rw [List.map_cons, collect]
      exact (bounded_bind row _ _ (fun y =>
        (mapValue_allRequests (fun o => o ∈ row) (List.cons y) _).mpr ih)).mpr (h x)

/-- A second supply preserves both sites. Arguments use the outer
plan first, results use the inner plan first. -/
theorem twice (outer : Plan n Key Payload Response E B)
    (inner : Plan n Key Payload Response B A)
    (first : Plan n Key Payload Response C D)
    (last : Plan n Key Payload Response D F)
    (f : A → Computation n Key Payload Response C) :
    wrap outer last (wrap inner first f) =
      wrap (.chain outer inner) (.chain first last) f := by
  funext x
  rw [wrap_eq_insert, wrap_eq_insert, wrap_eq_insert,
      insert_eq_map, insert_eq_map, insert_eq_map, mapValue_comp]
  rfl

theorem forwarding (f : A → Computation n Key Payload Response C) :
    wrap .keep .keep f = f := by
  funext x
  rw [wrap_eq_insert, insert_eq_map]
  change mapValue id (f x) = f x
  induction f x with
  | pure _ => rfl
  | request occurrence payload _ ih =>
      exact congrArg (Computation.request occurrence payload) (funext ih)

end Yulang.CallbackArguments
