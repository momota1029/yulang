import Fresh.EffectPayloadSafety

/-! One explicitly reinstalled, parametric handler inside a state
    loop. A family can contain all three operations. Its argument
    list never contains the local variable chosen for echo. -/
namespace Fresh.Effect
open Interval Payload
variable {a : Shape}

namespace Cell

theorem fits_subtract {n} {c : Cell} {x : Groups n} {p b v ρ}
    (fit : c.Fits x p b v ρ) (k) :
    c.Fits (x.subtract p k .total) p b v ρ := by
  have incl {key t} (m : c.Reaches (x.subtract p k .total) p key t) :
      c.Reaches x p key t := by
    obtain ⟨o,m,rest⟩ := m
    exact ⟨o,(List.mem_filter.mp m).1,rest⟩
  exact ⟨fun _ m => fit.1 _ (incl m),fun _ m => fit.2 _ (incl m)⟩

end Cell

namespace Payload.Job

def listen (j : Job a) (k : Key) := {j with echo := some k}

def DistinctKey (j : Job a) (k : Key) := k ≠ j.cell.write ∧ k ≠ j.cell.read

instance (j : Job a) (k : Key) : Decidable (j.DistinctKey k) := by
  unfold DistinctKey
  infer_instance

theorem listening {j : Job a} {k} (ne : j.DistinctKey k) :
    (j.listen k).world.target = some (origin (home _).zone k) := by
  have openKey : (j.listen k).world.openAt (home _) k :=
    ⟨fun e => ne.1 (congrArg Mark.key e),fun e => ne.2 (congrArg Mark.key e)⟩
  unfold World.target
  exact ite_eq_left openKey

end Payload.Job

namespace Source

def inferEcho (e : Source [] a) (i : Inputs) (key : Key) (arm : Echo.Arm)
    (v : Center.Declarations) : Option (Answer a) :=
  (e.job i).bind fun j =>
    if j.DistinctKey key ∧ arm.check = true then (j.listen key).infer v else none

/-- Quantify over the local payload independently of the shared center
    and of the answer. The rank-two field sees neither operation IDs
    nor a list of the types used in this program. -/
def EchoTyping (e : Source [] a) (i : Inputs) (key : Key) (arm : Echo.Arm)
    (v ρ t) :=
  (∀ σ, RankTwo.Builds v arm.record σ) ∧
    ∃ j, e.Describes i j ∧ j.DistinctKey key ∧ (j.listen key).Typing v ρ t

theorem echo_found (e : Source [] a) (i key arm v ans) :
    e.inferEcho i key arm v = some ans ↔
      arm.check = true ∧ ∃ j, e.Describes i j ∧ j.DistinctKey key ∧
        (j.listen key).infer v = some ans := by
  rw [inferEcho,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨j,m,ok⟩
    split at ok
    · rename_i good
      exact ⟨good.2,j,(job_exact ..).mp m,good.1,ok⟩
    · contradiction
  · rintro ⟨h,j,desc,ne,ok⟩
    exact ⟨j,(job_exact ..).mpr desc,by rw [ite_eq_left ⟨ne,h⟩]; exact ok⟩

theorem echo_principal (e : Source [] a) (i key arm v ρ t) :
    (∃ ans, e.inferEcho i key arm v = some ans ∧ ans.Accepts v ρ t) ↔
      e.EchoTyping i key arm v ρ t := by
  simp only [echo_found,EchoTyping,← RankTwo.generic_exact,← Echo.Arm.fast_rank,
    ← Job.principal]
  constructor
  · rintro ⟨ans,⟨h,j,d,ne,ok⟩,adm⟩
    exact ⟨h,j,d,ne,ans,ok,adm⟩
  · rintro ⟨h,j,d,ne,ans,ok,adm⟩
    exact ⟨ans,⟨h,j,d,ne,ok⟩,adm⟩

theorem echo_witness {e : Source [] a} {i key arm v ans}
    (h : e.inferEcho i key arm v = some ans) : ∃ ρ, Center.Admits v ans.table ρ := by
  obtain ⟨_,j,_,_,ok⟩ := (echo_found ..).mp h
  exact (j.listen key).witness ok

theorem echo_rejection (e : Source [] a) (i key arm v) :
    e.inferEcho i key arm v = none ↔ ¬ ∃ ρ t, e.EchoTyping i key arm v ρ t := by
  constructor
  · rintro no ⟨ρ,t,ty⟩
    obtain ⟨ans,h,_⟩ := (e.echo_principal ..).mpr ty
    rw [no] at h
    contradiction
  · intro no
    cases ok : e.inferEcho i key arm v with
    | none => rfl
    | some ans =>
      obtain ⟨ρ,adm⟩ := echo_witness ok
      exact False.elim (no ⟨ρ,ρ ans.center,(e.echo_principal ..).mp
        ⟨ans,ok,ρ,fun _ _ => rfl,rfl,adm⟩⟩)

end Source
end Fresh.Effect
