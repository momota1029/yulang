import Fresh.EffectJointRows
import Fresh.EffectDefaultTrace

/-! Membership alone cannot distinguish one request from two requests
    to the same operation. Keep an ordered upper bound before applying
    a shallow handler, and forget multiplicity only at the end. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
open Defaults
variable {A B : Type}

inductive Path : Tree A → List Op → A → Prop
  | done {v} : Path (.done v) [] v
  | ask {op i k ops v} (x : Op.Reply op) :
      Path (k x) ops v → Path (.request op i k) (op :: ops) v

theorem Path.then_inv {t : Tree A} {f : A → Tree B} {ops v}
    (h : Path (t.bind f) ops v) :
    ∃ a xs ys, Path t xs a ∧ Path (f a) ys v ∧ ops = xs ++ ys := by
  induction t generalizing ops with
  | fail => rw [Tree.bind] at h; cases h
  | done a => exact ⟨a,[],ops,.done,h,rfl⟩
  | request o i k ih =>
    rw [Tree.bind] at h
    cases h with
    | ask x rest =>
      obtain ⟨a,xs,ys,l,r,rfl⟩ := ih x rest
      exact ⟨a,o :: xs,ys,.ask x l,r,rfl⟩

theorem Path.agrees {t : Tree A} {ops v xs} (h : Path t ops v) (forecast : t.Along xs) :
    ops = xs := by
  induction h generalizing xs with
  | done => exact Eq.symm forecast
  | ask x _ ih =>
    obtain ⟨xs,rfl,all⟩ := forecast
    exact congrArg _ (ih (all x))

theorem path_exists {t : Tree A} {row p} (h : Tree.Safe row p t) :
    ∃ ops v, Path t ops v := by
  induction t with
  | fail => contradiction
  | done => exact ⟨_,_,.done⟩
  | request o i k ih =>
    have reply : o.Reply := by cases o with | number => exact (0 : Int) | flag => exact false
    obtain ⟨xs,v,rest⟩ := ih reply (h.2 reply)
    exact ⟨_,_,.ask reply rest⟩

theorem tighten {t : Tree A} {row p new} (h : Tree.Safe row p t)
    (bound : ∀ {ops v}, Path t ops v → ops ⊆ new) : Tree.Safe new p t := by
  induction t with
  | fail => contradiction
  | done => exact h
  | request o i k ih =>
    obtain ⟨xs,v,hit⟩ := path_exists h
    cases hit with
    | ask x path =>
      exact ⟨bound (.ask x path) (.head _),fun r =>
        ih r (h.2 r) fun sub _ mem => bound (.ask r sub) (.tail _ mem)⟩

structure Bounded (row : List Op) (post : A → Prop) (t : Tree A) : Prop where
  safe : Tree.Safe row post t
  order : ∀ {ops v}, Path t ops v → ops.Sublist row

theorem Bounded.pure {p : A → Prop} {v} (h : p v) : Bounded [] p (.done v) :=
  ⟨h,fun path => by cases path; exact .slnil⟩

theorem Path.post {p : A → Prop} {u : Tree A} {ws a row}
    (path : Path u ws a) (ok : Tree.Safe row p u) : p a := by
  induction path with
  | done => exact ok
  | ask x _ ih => exact ih (ok.2 x)

theorem Bounded.seq {l r : List Op} {p : A → Prop} {q : B → Prop} {t : Tree A} {f : A → Tree B}
    (h : Bounded l p t) (next : ∀ a, p a → Bounded r q (f a)) :
    Bounded (l ++ r) q (t.bind f) := by
  refine ⟨(h.safe.weaken (fun _ mem => List.mem_append_left _ mem)).bind
    (fun a sat => (next a sat).safe.weaken (fun _ mem => List.mem_append_right _ mem)),?_⟩
  intro ops v path
  obtain ⟨a,xs,ys,left,right,rfl⟩ := path.then_inv
  exact (h.order left).append ((next a (left.post h.safe)).order right)

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
