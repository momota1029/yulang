import Yulang.Directed

/- A finite model for the Japanese essay on algebraic effects.
   One operation, one boundary. No elaboration of Yulang source is assumed. -/
namespace CoinTree

inductive Tree (A : Type) where
  | ret (x : A)
  | fork (left right : Tree A)

variable {A B D R : Type}

def graft (t : Tree A) (f : A → Tree B) : Tree B :=
  match t with
  | .ret x => f x
  | .fork l r => .fork (graft l f) (graft r f)

theorem graft_assoc (t : Tree A) (f : A → Tree B) (g : B → Tree D) :
    graft (graft t f) g = graft t (fun x => graft (f x) g) := by
  induction t with
  | ret => rfl
  | fork l r hl hr => simp only [graft, hl, hr]

def fold (e : A → R) (c : R → R → R) : Tree A → R
  | .ret x => e x
  | .fork l r => c (fold e c l) (fold e c r)

theorem fold_unique (e : A → R) (c : R → R → R) (h : Tree A → R)
    (leaf : ∀ x, h (.ret x) = e x) (node : ∀ l r, h (.fork l r) = c (h l) (h r))
    (t : Tree A) : h t = fold e c t := by
  induction t with
  | ret x => exact leaf x
  | fork l r hl hr => simp only [node, fold, hl, hr]

open Yulang.Directed

abbrev M (A : Type) := Computation 1 Unit Unit Bool A

def embed : Tree A → M A
  | .ret x => .pure x
  | .fork l r => .request (raw ()) () (fun b => if b then embed l else embed r)

theorem embed_graft (t : Tree A) (f : A → Tree B) :
    embed (graft t f) = (embed t).bind (fun x => embed (f x)) := by
  induction t with
  | ret => rfl
  | fork l r hl hr =>
    simp only [embed, graft, Computation.bind]
    apply congrArg (Computation.request _ ())
    funext b
    cases b
    · exact hr
    · exact hl

def merge (l r : M (List A)) : M (List A) :=
  l.bind fun xs => r.bind fun ys => .pure (xs ++ ys)

/-- Re-enter the handler on both continuations. Forward protected requests. -/
def gather (t : M A) : M (List A) :=
  match t with
  | .pure x => .pure [x]
  | .request o p k =>
    if Capturable [()] o then merge (gather (k true)) (gather (k false))
    else .request o p (fun b => gather (k b))

theorem gather_shallow (t : M A) :
    gather t = Computation.shallowHandle [()] (fun x => .pure [x])
      (fun _ _ k => merge (gather (k true)) (gather (k false))) t := by
  induction t with
  | pure => rfl
  | request o p k ih =>
    simp only [gather, Computation.shallowHandle]
    split
    · rfl
    · exact congrArg (Computation.request o p) (funext ih)

theorem gather_embed (t : Tree A) :
    gather (embed t) = .pure (fold (fun x => [x]) (fun xs ys => xs ++ ys) t) := by
  have cap : Capturable [()] (raw () : Occurrence 1 Unit) := by simp [Capturable, raw]
  induction t with
  | ret => rfl
  | fork l r hl hr =>
    simp only [embed, gather, cap, ite_true, Bool.false_eq_true, ite_false, hl, hr]
    rfl

def bit : M Nat := .request (raw ()) () fun b => .pure (if b then 1 else 0)

def nested (allow : Permission Unit) : M (List (List Nat)) :=
  let callback := bit.mapRequests (protect 0 allow)
  let inner := gather (bit.bind fun x => callback.bind fun y => .pure (x + y))
  gather (inner.mapRequests (release 0 allow))

theorem protected_result :
    nested allowNone = .pure [[2, 1], [2, 0], [1, 1], [1, 0]] := by rfl

theorem allowed_result : nested allowAll = .pure [[2, 1, 1, 0]] := by rfl

#print axioms graft_assoc
#print axioms fold_unique
#print axioms embed_graft
#print axioms gather_shallow
#print axioms gather_embed
#print axioms protected_result
#print axioms allowed_result

end CoinTree
