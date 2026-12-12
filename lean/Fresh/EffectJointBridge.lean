import Fresh.EffectJointOrigin

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
open Defaults
variable {n : Nat} {A : Type}

def Arm.install (z : Zone n) (h : Arm) (t : Trace n A) : Trace n A :=
  t.handle (Fresh.Effect.origin z (keyOf h.op)) (fun _ => true) Trace.ret
    (fun i k => k (encode h.op (h.answer (decodeInt i))))

theorem different {p q : Zone n} {a b : Op} (ne : a ≠ b) :
    Fresh.Effect.origin p (keyOf a) ≠ Fresh.Effect.origin q (keyOf b) :=
  fun eq => ne ((same_key ..).mp (congrArg Mark.key eq))

theorem Arm.compatible (z : Zone n) (h : Arm) (t : Tree A) :
    h.install z (trace z t) = trace z (h.handle t) := by
  induction t with
  | fail | done => rfl
  | request o i k ih =>
    by_cases hit : h.op = o
    · subst o
      rw [h.matches_op]
      simp only [install,trace,Trace.handle,and_self,ite_true,round_int,round_reply]
    · rw [h.pass i k hit]
      have ne := different (p := z) (q := z) (Ne.symm hit)
      rw [trace,install,Trace.handle,trace]
      simp only [ne,false_and,↓reduceIte]
      exact congrArg _ (funext fun x => ih (decode o x))

theorem Arm.protected (z : Zone n) (h : Arm) (i : Fin n) (mask : Permission)
    (hidden : mask.admits h.op.parent = false) (t : Tree A) :
    h.install (enter z i mask) (trace z t) = trace z t := by
  induction t with
  | fail | done => rfl
  | request o j k ih =>
    have ne : Fresh.Effect.origin z (keyOf o) ≠
        Fresh.Effect.origin (enter z i mask) (keyOf h.op) := by
      by_cases e : o = h.op
      · subst o
        intro eq
        have bad := (visible_exact z (keyOf h.op) i mask).mp eq
        rw [parent_permission,hidden] at bad
        contradiction
      · exact different e
    rw [trace,install,Trace.handle]
    simp only [ne,false_and,↓reduceIte]
    exact congrArg _ (funext fun x => ih (decode o x))

theorem Arm.visible (z : Zone n) (h : Arm) (i : Fin n) (mask : Permission)
    (visible : mask.admits h.op.parent = true) (t : Tree A) :
    h.install (enter z i mask) (trace z t) = trace z (h.handle t) := by
  rw [← h.compatible z,install,install]
  have eq := (visible_exact z (keyOf h.op) i mask).mpr (by rwa [parent_permission])
  rw [eq]

def installAll (z : Zone n) (t : Trace n A) : List Arm → Trace n A
  | [] => t
  | h :: hs => installAll z (h.install z t) hs

theorem stack_exact (z : Zone n) (t : Tree A) (hs : List Arm) :
    installAll z (trace z t) hs = trace z (handleAll t hs) := by
  induction hs generalizing t with
  | nil => rfl
  | cons h hs ih => rw [installAll,handleAll,h.compatible,ih]

theorem Block.machine_safe (e : Block) {r} (ok : e.infer = some r)
    (z : Zone n) (hs : List Arm) :
    (installAll z (trace z e.run) hs).Fits (marked z (residual r.ops hs)) (postValue r.Supports) := by
  rw [stack_exact,trace_exact]
  exact (e.handled ok hs).safe

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
