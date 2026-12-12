import Fresh.EffectJointBridge

/-! Explicitly resolved T2 permissions for each handler and a T3
    result annotation. Missing output annotation is represented by
    glob. The inputs are closed: no unsolved row variable is tested. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
open Defaults

structure Catcher where
  mask : Permission
  arm : Arm

def permits (cs : List Catcher) := cs.all fun c => c.mask.allows (keyOf c.arm.op)

def Authorized (cs : List Catcher) :=
  ∀ c ∈ cs, c.mask.admits c.arm.op.parent = true

theorem permits_exact (cs) : permits cs = true ↔ Authorized cs := by
  simp only [permits,List.all_eq_true,parent_permission,Authorized]

def rest (ops : List Op) (cs : List Catcher) := residual ops (cs.map Catcher.arm)

def conforms (ops : List Op) (cs : List Catcher) (output : Permission) :=
  (rest ops cs).all outputCheck
where outputCheck (o : Op) := output.allows (keyOf o)

theorem conforms_exact (ops cs output) :
    conforms ops cs output = true ↔
      ∀ p ∈ parents (rest ops cs), output.admits p = true := by
  simp only [conforms,conforms.outputCheck,List.all_eq_true,parent_permission,parents,
    List.mem_eraseDups,List.mem_map]
  constructor
  · rintro all _ ⟨o,h,rfl⟩
    exact all o h
  · exact fun all o h => all _ ⟨o,h,rfl⟩

variable {n : Nat} {A : Type}

def under (z : Zone n) (i : Fin n) (t : Trace n A) : List Catcher → Trace n A
  | [] => t
  | c :: cs => under z i (c.arm.install (enter z i c.mask) t) cs

theorem under_exact (z : Zone n) (i : Fin n) (t : Tree A) (cs : List Catcher)
    (allowed : Authorized cs) :
    under z i (trace z t) cs = trace z (handleAll t (cs.map Catcher.arm)) := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih =>
    rw [under,List.map_cons,handleAll,c.arm.visible z i c.mask (allowed c (.head _))]
    exact ih _ fun x h => allowed x (.tail c h)

namespace Block
variable (e : Block)

def check (cs : List Catcher) (output : Permission) : Option (Report e.size) :=
  e.infer.bind fun r =>
    if permits cs && conforms r.ops cs output then some {r with ops := rest r.ops cs} else none

theorem checked (cs output r) :
    e.check cs output = some r ↔
      ∃ a, e.infer = some a ∧ Authorized cs ∧
        (∀ p ∈ parents (rest a.ops cs), output.admits p = true) ∧
        r = {a with ops := rest a.ops cs} := by
  rw [check,Option.bind_eq_some_iff]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  rw [← permits_exact,← conforms_exact,← and_assoc,← Bool.and_eq_true]
  cases permits cs && conforms a.ops cs output <;> simp [eq_comm]

theorem accepted (cs output) :
    (∃ r, e.check cs output = some r) ↔
      e.HasSolution ∧ Authorized cs ∧
        ∀ p ∈ parents (rest e.operations cs), output.admits p = true := by
  rw [← e.feasible]
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨a,ok,t2,t3,_⟩ := (e.checked ..).mp h
    rw [((e.inferred _).mp ok).2] at t3
    exact ⟨⟨a,ok⟩,t2,t3⟩
  · rintro ⟨⟨a,ok⟩,t2,t3⟩
    refine ⟨_,(e.checked ..).mpr ⟨a,ok,t2,?_,rfl⟩⟩
    rwa [((e.inferred _).mp ok).2]

theorem checked_safe {cs output r} (ok : e.check cs output = some r) (z : Zone n) (i : Fin n) :
    (under z i (trace z e.run) cs).Fits (fun event => output.admits event.key.parent = true)
      (postValue r.Supports) := by
  obtain ⟨a,h,t2,t3,rfl⟩ := (e.checked ..).mp ok
  rw [under_exact _ _ _ _ t2]
  have bound := (e.handled h (cs.map Catcher.arm)).safe
  have allowed : ∀ o ∈ rest a.ops cs, output.admits o.parent = true := by
    intro o mem
    apply t3
    simp only [parents,List.mem_eraseDups,List.mem_map]
    exact ⟨o,mem,rfl⟩
  generalize handleAll e.run (cs.map Catcher.arm) = t at bound ⊢
  induction t with
  | fail => contradiction
  | done => exact bound
  | request o j k ih =>
    have perm := allowed o bound.1
    exact ⟨by cases o <;> exact perm,fun v => ih _ (bound.2 (decode o v))⟩

end Block
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
