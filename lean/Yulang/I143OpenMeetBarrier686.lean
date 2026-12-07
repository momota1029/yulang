import Yulang.I143JoinParser686

/-! Union keeps a tied profile, but general intersection does not:
a field can be known present through one side while the other side
adds a distinct optional observation. -/
namespace Yulang.I143.C686.OpenMeetBarrier
open Common (Ty rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (profile)
open C684.OpenOnly (concrete surface field_mask optional_mask observe_succ)

def env : E := ⟨fun _ => .top,fun _ => []⟩
def exampleLeft : Ty := concrete (fun _ => .base .bool) [1] [1]
def exampleRight : Ty := concrete (fun _ => .base .unit) [] [1]
def source : Ty := .inter exampleLeft exampleRight

theorem observed :
    ProbeAt rowLe 0 env (Common.observeTy 1 source) (.field 1 .trivial) ∧
    ProbeAt rowLe 0 env (Common.observeTy 1 source) (.optional 1 (.base .unit)) ∧
    ¬ ProbeAt rowLe 0 env (Common.observeTy 1 source) (.field 1 (.base .unit)) := by
  change ProbeAt rowLe 0 env (.inter (Common.observeTy 1 exampleLeft) (Common.observeTy 1 exampleRight))
      (.field 1 .trivial) ∧
    ProbeAt rowLe 0 env (.inter (Common.observeTy 1 exampleLeft) (Common.observeTy 1 exampleRight))
      (.optional 1 (.base .unit)) ∧
    ¬ ProbeAt rowLe 0 env (.inter (Common.observeTy 1 exampleLeft) (Common.observeTy 1 exampleRight))
      (.field 1 (.base .unit))
  unfold exampleLeft exampleRight
  rw [observe_succ,observe_succ]
  repeat rw [CommonFinite.probeAt_inter]
  constructor
  · apply Or.inl
    exact (field_mask _ _ _ 1 0 env [] _).mpr ⟨⟨List.mem_cons_self,List.not_mem_nil⟩,trivial⟩
  constructor
  · apply Or.inr
    apply (optional_mask _ [] [1] (fun _ h => by cases h) 1 0 env [] _).mpr
    left
    exact ⟨⟨List.mem_cons_self,List.not_mem_nil⟩,rfl⟩
  · rintro (L | R)
    · have wrong := ((field_mask _ [1] [1] 1 0 env [] _).mp L).2
      contradiction
    · exact List.not_mem_nil ((field_mask _ [] [1] 1 0 env [] _).mp R).1.1

theorem tied_impossible (p : Nat → Ty) (m c : List Nat) (sub : ∀ l ∈ m, l ∈ c) :
    ¬ Common.Equivalent source (concrete p m c) := by
  rintro ⟨h,k⟩
  have req := (producerLeAt_iff_probe _ _ _).mp (k 1 0) env (.field 1 .trivial) observed.1
  have opt := (producerLeAt_iff_probe _ _ _).mp (k 1 0) env (.optional 1 (.base .unit)) observed.2.1
  rw [observe_succ] at req opt
  have mHit := ((field_mask _ _ _ 1 0 env [] _).mp req).1.1
  have cHit := sub 1 mHit
  have q := (optional_mask _ _ _ sub 1 0 env [] _).mp opt
  have payload : ProbeAt rowLe 0 env (Common.observeTy 0 (p 1)) (.base .unit) := by
    simpa [profile,cHit] using q
  have later : ProbeAt rowLe 0 env (Common.observeTy 1 (concrete p m c)) (.field 1 (.base .unit)) := by
    rw [observe_succ]
    exact (field_mask _ _ _ 1 0 env [] _).mpr ⟨⟨mHit,List.not_mem_nil⟩,payload⟩
  exact observed.2.2 ((producerLeAt_iff_probe _ _ _).mp (h 1 0) env (.field 1 (.base .unit)) later)

end Yulang.I143.C686.OpenMeetBarrier
