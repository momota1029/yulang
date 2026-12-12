import Fresh.IntervalPairTable

/-! A single observation returns a constructor and delayed projections.
    False selects a field child or a result. True selects a domain. -/
namespace Fresh.Interval.Rigid.Pair
open Refine Small Indexed.Projection

structure Frame where
  shape : Input
  next : Bool → Option Request

def frame (v : Labels) (s : Span) : Frame :=
  match s.hi with
  | .field k a :: _ =>
    ⟨.field k .any,fun neg =>
      if neg then none else some (if v k then seed a else follow s false)⟩
  | .arr .. :: _ => ⟨.arr .any .any,fun neg => some (follow s neg)⟩
  | .atom b :: _ => ⟨.atom b,fun _ => none⟩
  | _ => ⟨.any,fun _ => none⟩

def branch (x : Input) (neg : Bool) : Option Input :=
  match x with
  | .field _ a => if neg then none else some a
  | .arr a b => some (if neg then a else b)
  | _ => none

variable {v : Labels} {ds : Constraints} {s : Span} {x : Input}

theorem frame_correct (c : Indexed.Closed ds)
    (ok : Built v (graph ds) s x) :
    (frame v s).shape = head x ∧ ∀ neg,
    match (frame v s).next neg, branch x neg with
    | none,none => True
    | some q,some y => Built v (graph ds) (q.eval c) y
    | _,_ => False := by
  cases x with
  | any => change s.hi = [] at ok; simp [frame,ok,head,branch]
  | atom b =>
    cases eq : s.hi with
    | nil => exact False.elim (ok.1 eq)
    | cons a as =>
      have shape := ok.2 a (by simp [eq])
      cases a <;> simp [tag] at shape
      subst_vars
      simp [frame,eq,branch,head]
  | field k a =>
    cases eq : s.hi with
    | nil => exact False.elim (ok.1.1 eq)
    | cons u us =>
      have m : u ∈ s.hi := by simp [eq]
      have shape := ok.1.2 _ m
      cases u <;> simp [tag] at shape
      subst_vars
      rename_i key arg
      have sub := ok.2
      cases inv : v key <;> simp [frame,eq,branch,head,inv,root_eq,step_eq] at sub ⊢
      · exact sub
      · exact sub.1
  | arr a b =>
    cases eq : s.hi with
    | nil => exact False.elim (ok.1.1 eq)
    | cons u us =>
      have shape := ok.1.2 u (by simp [eq])
      cases u <;> simp [tag] at shape
      simp only [frame,eq,head,branch,true_and,step_eq]
      intro neg
      cases neg
      · exact ok.2.2
      · exact ok.2.1

end Fresh.Interval.Rigid.Pair
